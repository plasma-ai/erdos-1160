module

public import Erdos1160.Order2268NormalizedMatching
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Counting normalized matchings on the coset models
-/

@[expose] public section

open Subgroup MulAction Equiv Finset

namespace Erdos1160.Order2268CosetData

variable {A : Type*} [Group A] [Finite A]

private theorem even_of_stable_matching {X : Type*} [Finite X] (t : FreeMatching X)
    (B : Set X) (h : ∀ x, t.val x ∈ B ↔ x ∈ B) : 2 ∣ Nat.card B := by
  classical
  let _ : Fintype B := Fintype.ofFinite _
  let v := t.val.subtypePerm h
  have hv : v ^ 2 = 1 := by
    ext x
    exact congrArg (fun p : Perm X => p x.val) t.property.1
  have hd := Perm.two_dvd_card_support hv
  rwa [show v.support = univ from eq_univ_of_forall fun x => Perm.mem_support.mpr
    fun hh => t.property.2 x.val (congrArg Subtype.val hh), card_univ, ← Nat.card_eq_fintype_card] at hd

private theorem fixed_not_in_large_orbit {K X : Type*} [Group K] [MulAction K X]
    (x y : X) (hfixed : ∀ g : K, g • y = y) (hsize : 1 < Nat.card (orbit K x)) :
    y ∉ orbit K x := by
  intro h
  have he : orbit K y = {y} := by
    ext z
    exact ⟨fun ⟨g, hg⟩ => hg ▸ hfixed g, fun hz => hz ▸ mem_orbit_self _⟩
  have horb : orbit K x = {y} := (orbit_eq_iff.mpr h).symm.trans he
  rw [Nat.card_coe_set_eq, horb, Set.ncard_singleton] at hsize
  omega

abbrev MatchingModel (d : Order2268CosetData A) :=
  Σ i : Fin d.rows, {t : FreeMatching d.Space // d.Matches i t}

private theorem card_row (d : Order2268CosetData A) (i : Fin d.rows) :
    Nat.card {t : FreeMatching d.Space // d.Matches i t} ≤ 28 * (6 * 654729075) := by
  classical
  let K := stabilizer A (d.rep i)
  let T := {t : FreeMatching d.Space // d.Matches i t}
  by_cases hh : Nonempty T
  swap
  · have : IsEmpty T := not_nonempty_iff.mp hh
    exact (Nat.card_of_isEmpty (α := T)).le.trans (Nat.zero_le _)
  obtain ⟨x, hx⟩ := hh.some.property.moved
  let B := orbit K x
  have hx' : B.ncard = 3 ∨ B.ncard = 9 := hx
  have hX := hh.some.property.card_space
  let Z (z : d.Space) := {t : T // t.val.val x = z}
  have hcost (z : d.Space) : Nat.card (Z z) ≤ 6 * 654729075 := by
    by_cases hZ : Nonempty (Z z)
    swap
    · have : IsEmpty (Z z) := not_nonempty_iff.mp hZ
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    let C := orbit K z
    let t := hZ.some.val.val
    have he (y : d.Space) : y ∈ B ↔ t.val y ∈ C := by
      have hh := hZ.some.val.property.orbit_iff x y
      rwa [hZ.some.property] at hh
    have hBC : B.ncard = C.ncard := Nat.card_congr (t.val.subtypeEquiv he)
    have hdis : Disjoint B C := (orbit.eq_or_disjoint (G := K) x z).resolve_left fun h => by
      change B = C at h
      have hh := even_of_stable_matching t B (fun y => (Iff.of_eq (congrArg (fun S : Set d.Space => t.val y ∈ S) h)).trans (he y).symm)
      change 2 ∣ B.ncard at hh
      omega
    have hfixed0 (g : K) : g • (none : d.Space) = none := rfl
    have hfixedr (g : K) : g • d.rep i = d.rep i := g.property
    have hd0 : Disjoint ({none, d.rep i} : Set d.Space) (B ∪ C) := by
      apply Set.disjoint_left.mpr
      intro y hy hz
      rcases Set.mem_insert_iff.mp hy with rfl | hr
      · rcases hz with hb | hc
        · exact fixed_not_in_large_orbit x none hfixed0 (by change 1 < B.ncard; omega) hb
        · exact fixed_not_in_large_orbit z none hfixed0 (by change 1 < C.ncard; omega) hc
      · have hrr : y = d.rep i := hr
        subst y
        rcases hz with hb | hc
        · exact fixed_not_in_large_orbit x (d.rep i) hfixedr (by change 1 < B.ncard; omega) hb
        · exact fixed_not_in_large_orbit z (d.rep i) hfixedr (by change 1 < C.ncard; omega) hc
    let R := (({none, d.rep i} ∪ (B ∪ C))ᶜ : Set d.Space)
    have hrem := Set.ncard_add_ncard_compl (({none, d.rep i} : Set d.Space) ∪ (B ∪ C))
    rw [Set.ncard_union_eq hd0, Set.ncard_pair (show none ≠ d.rep i by intro h; cases h),
      Set.ncard_union_eq hdis, ← hBC, hX] at hrem
    change 2 + (B.ncard + B.ncard) + Nat.card R = 28 at hrem
    let W := {t : FreeMatching d.Space // t.val none = d.rep i ∧ ∀ y, y ∈ B ↔ t.val y ∈ C}
    let code (v : Z z) : W := ⟨v.val.val, v.val.property.swap, fun y => by
      have hh := v.val.property.orbit_iff x y
      rwa [v.property] at hh⟩
    have hi : Function.Injective code := by
      intro s v h
      exact Subtype.ext (Subtype.ext (congrArg (fun w : W => w.val) h))
    have cap := Nat.card_le_card_of_injective code hi
    have applyBound (h k : ℕ) (hk : 0 < k) (hb : B.ncard = h) (hr : Nat.card R = 2*k) :
        Nat.card (Z z) ≤ h.factorial * ((2*k).factorial / (2^k * k.factorial)) :=
      cap.trans (card_matchings_swapping_orbits_le none (d.rep i) B C hk hb (hBC.symm.trans hb) hr)
    rcases hx' with hb | hb
    · exact (applyBound 3 10 (by decide) hb (by omega)).trans_eq (by decide +kernel)
    · exact (applyBound 9 4 (by decide) hb (by omega)).trans (by decide +kernel)
  let _ : Fintype d.Space := Fintype.ofFinite _
  have hcard := Nat.card_congr (Equiv.sigmaFiberEquiv (fun t : T => t.val.val x)).symm
  change Nat.card T = Nat.card (Σ z, Z z) at hcard
  rw [Nat.card_sigma] at hcard
  change Nat.card T ≤ _
  rw [hcard]
  exact (sum_le_sum (s := univ) (fun z _ => hcost z)).trans_eq (by
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card, hX])

/-- The complete matching choice for each ordered Sylow coset template. -/
theorem card_matchingModel_le (d : Order2268CosetData A) :
    Nat.card d.MatchingModel ≤ 3 * 28 * (6 * 654729075) := by
  change Nat.card (Σ i : Fin d.rows, {t : FreeMatching d.Space // d.Matches i t}) ≤ _
  rw [Nat.card_sigma]
  have h := sum_le_sum (s := univ) fun i _ => card_row d i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  have hr : d.rows ≤ 3 := by cases d <;> simp [rows]
  exact h.trans ((Nat.mul_le_mul_right _ hr).trans_eq (by decide))

end Erdos1160.Order2268CosetData

/-- info: 'Erdos1160.Order2268CosetData.card_matchingModel_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order2268CosetData.card_matchingModel_le
