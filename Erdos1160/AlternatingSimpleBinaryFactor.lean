module

public import Erdos1160.MarkedAlternatingGenerators
public import Erdos1160.PrimeOrderPermutationImages
public import Erdos1160.AlternatingRankTwoBinaryComponent

/-!
# The binary component inequality for every alternating simple group
-/

@[expose] public section

namespace Erdos1160

private theorem small_alternating_order_arithmetic {d s u : ℕ} (hd : 5 ≤ d) (hu : d ≤ 10)
    (hs : s = d.factorial / 2) (hs0 : 0 < s) (hu0 : 0 < u)
    (hout : u * s ≤ (if d = 8 then primeOrderPermutationCount d 7 else s) * primeOrderPermutationCount d 3) :
    2 * ordProj[2] s * ordProj[2] u ≤ oddPart s ^ 2 := by
  let B := if d = 8 then 352 else primeOrderPermutationCount d 3
  have he : (if d = 8 then primeOrderPermutationCount d 7 else s) * primeOrderPermutationCount d 3 =
      B * s := by
    rw [hs]
    dsimp [B]
    interval_cases d <;> decide +kernel
  have h : ordProj[2] u ≤ B := (Nat.ordProj_le 2 hu0.ne').trans
    (Nat.le_of_mul_le_mul_right (hout.trans_eq he) hs0)
  apply (Nat.mul_le_mul_left _ h).trans
  rw [hs]
  dsimp [B]
  interval_cases d <;> decide +kernel

theorem alternating_binary_factor_of_le_ten {d : ℕ} (hd : 5 ≤ d) (hu : d ≤ 10) :
    let A := alternatingGroup (Fin d)
    2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤
      oddPart (Nat.card A) ^ 2 := by
  classical
  let H := alternatingGroup (Fin d)
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let : Finite (MulAut H) :=
    Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective
  have hs : 2 * Nat.card H = d.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using two_mul_nat_card_alternatingGroup (α := Fin d)
  have hcent : Subgroup.center H = ⊥ := alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ d by omega))
  obtain ⟨a, y, hgen, hy, ha⟩ := alternating_small_marked_pair hd hu
  let Q : Set H := {g | orderOf g = 3}
  have hQ := card_prime_order_subgroup_le H Nat.prime_three
  have hyQ (f : MulAut H) : f y ∈ Q := (orderOf_injective f.toMonoidHom f.injective y).trans hy
  have hsize : Nat.card H = d.factorial / 2 := by rw [← hs]; omega
  apply small_alternating_order_arithmetic (d := d) hd hu hsize Nat.card_pos Nat.card_pos
  by_cases he : d = 8
  · let P : Set H := {g | orderOf g = 7}
    have hP := card_prime_order_subgroup_le H (by decide : Nat.Prime 7)
    have haP (f : MulAut H) : f a ∈ P := (orderOf_injective f.toMonoidHom f.injective a).trans (ha he)
    rw [ite_eq_left he]
    exact (card_outer_mul_card_le_marked_images hcent a y hgen P Q haP hyQ).trans (Nat.mul_le_mul hP hQ)
  · have h := card_outer_mul_card_le_marked_images hcent a y hgen Set.univ Q (fun _ => Set.mem_univ _) hyQ
    have hfull : Nat.card (Set.univ : Set H) = Nat.card H :=
      (Nat.card_coe_set_eq (Set.univ : Set H)).trans (Set.ncard_univ H)
    rw [hfull] at h
    rw [ite_eq_right he]
    exact h.trans (Nat.mul_le_mul_left _ hQ)

/-- The alternating simple family satisfies the binary outer-order
hypothesis in every degree. -/
theorem binary_factor_of_alternating_simple_type {G : FiniteGrp.{0}} (h : IsAlternatingSimpleType G) :
    2 * ordProj[2] (Nat.card G) * ordProj[2] (Nat.card (OuterAutomorphismGroup G)) ≤
      oddPart (Nat.card G) ^ 2 := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  let A := alternatingGroup (Fin d)
  let f := MulAut.congr e
  have hconj (g : G) : f (MulAut.conj g) = MulAut.conj (e g) := by
    ext x
    simp [f, MulAut.congr, MulAut.conj_apply]
  have hO : Nat.card (OuterAutomorphismGroup G) = Nat.card (OuterAutomorphismGroup A) := by
    refine Nat.card_congr (QuotientGroup.congr (MulAut.conj (G := G)).range
      (MulAut.conj (G := A)).range f ?_).toEquiv
    apply le_antisymm
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨e g, (hconj g).symm⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨g, rfl⟩ := e.surjective z
      exact ⟨MulAut.conj g, ⟨g, rfl⟩, hconj g⟩
  rw [Nat.card_congr e.toEquiv, hO]
  by_cases hs : d ≤ 10
  · exact alternating_binary_factor_of_le_ten hd hs
  · exact alternating_binary_component_of_eleven_le (by omega)

end Erdos1160

/-- info: 'Erdos1160.binary_factor_of_alternating_simple_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_factor_of_alternating_simple_type
