module

public import Erdos1160.MinimalNormalSimpleFactors
public import Erdos1160.ProductSocleProfileClasses

import Mathlib.Data.SetLike.Fintype
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Simple socle profiles of finite groups with trivial solvable radical

Index the simple factors by a minimal normal subgroup and one of its own
minimal normal subgroups. Reindex this finite family by consecutive integers.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The socle has a profile of nonabelian simple groups. The empty profile
occurs exactly at order one. The number and orders of its factors are
bounded by the ambient order, and their product divides the ambient order. -/
theorem exists_nonabelian_simple_socle_profile (G : FiniteGrp.{0})
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    ∃ (k : ℕ) (s : Fin k → ℕ), (k = 0 ↔ Nat.card G = 1) ∧ k ≤ Nat.card G ∧
      (∀ i, 0 < s i ∧ s i ≤ Nat.card G) ∧ (∏ i, s i) ∣ Nat.card G ∧
      HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s G := by
  classical
  let I := {N : Subgroup G // IsMinimalNormalSubgroup N}
  let M (i : I) := {H : Subgroup i.val // IsMinimalNormalSubgroup H}
  let J := Sigma M
  let S (j : J) : Type := j.2.val
  let k := Nat.card J
  let index : J ≃ Fin k := Finite.equivFin J
  let T (i : Fin k) := FiniteGrp.of (S (index.symm i))
  have hsimple (i : Fin k) : IsSimpleGroup (T i) ∧ ¬ IsMulCommutative (T i) := by
    let j := index.symm i
    exact j.1.property.simple_nonabelian_factors_of_radical_free hrad j.2.property
  let curry : (∀ j : J, S j) ≃* (∀ i : I, ∀ m : M i, (m.val : Type)) :=
    { toEquiv := Equiv.piCurry fun (i : I) (m : M i) => (m.val : Type)
      map_mul' := by intro x y; rfl }
  let inner : (∀ i : I, ∀ m : M i, (m.val : Type)) ≃* (∀ i : I, (i.val : Type)) :=
    MulEquiv.piCongrRight fun i => minimalNormalPiMulEquivSelfOfRadicalFree i.property hrad
  let reindex : (∀ j : J, S j) ≃* (∀ i : Fin k, T i) :=
    { toEquiv := Equiv.piCongrLeft' S index
      map_mul' := by intro x y; rfl }
  let e : socle G ≃* (∀ i : Fin k, T i) :=
    (minimalNormalPiMulEquivSocle hrad).symm.trans (inner.symm.trans (curry.symm.trans reindex))
  let s (i : Fin k) := Nat.card (T i)
  have hprod : (∏ i, s i) = Nat.card (socle G) := by
    change (∏ i, Nat.card (T i)) = _
    rw [← Nat.card_pi]
    exact Nat.card_congr e.symm.toEquiv
  have hd : (∏ i, s i) ∣ Nat.card G := by
    rw [hprod]
    exact (socle G).card_subgroup_dvd_card
  have hG : 0 < Nat.card G := Nat.card_pos
  have hs (i : Fin k) : 2 ≤ s i := by
    let : IsSimpleGroup (T i) := (hsimple i).1
    exact Finite.one_lt_card
  have hpow : 2 ^ k ≤ Nat.card G := calc
    2 ^ k = ∏ _ : Fin k, (2 : ℕ) := by simp
    _ ≤ ∏ i, s i := prod_le_prod fun i _ => hs i
    _ ≤ Nat.card G := Nat.le_of_dvd hG hd
  have hklt : k < Nat.card G := (Nat.lt_two_pow_self (n := k)).trans_le hpow
  have hpos (h : 1 < Nat.card G) : 0 < k := by
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp h
    obtain ⟨N, -, hN⟩ := exists_minimal_le_of_wellFoundedLT
      (fun H : Subgroup G => H.Normal ∧ H ≠ ⊥) ⊤ ⟨inferInstance, top_ne_bot⟩
    let : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN.prop.2
    obtain ⟨H, -, hH⟩ := exists_minimal_le_of_wellFoundedLT
      (fun K : Subgroup N => K.Normal ∧ K ≠ ⊥) ⊤ ⟨inferInstance, top_ne_bot⟩
    let : Nonempty J := ⟨⟨⟨N, hN⟩, ⟨H, hH⟩⟩⟩
    exact Nat.card_pos
  refine ⟨k, s, ⟨fun hk => ?_, fun h => by omega⟩, hklt.le, ?_, hd, T, ?_, hrad, ⟨e⟩⟩
  · by_contra h
    exact (hpos (by omega)).ne' hk
  · intro i
    exact ⟨by have := hs i; omega, Nat.le_of_dvd hG ((dvd_prod_of_mem s (mem_univ i)).trans hd)⟩
  · exact fun i => ⟨rfl, hsimple i⟩

/-- At any order greater than one, the nonabelian simple socle factors
occupy one of the positive order profiles used by the counting bound. -/
theorem radical_free_positive_socle_profile_cover {n : ℕ} (hn : 1 < n)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    ∃ (j : Fin n) (s : Fin (j.val + 1) → Fin n),
      HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H)
        (fun i => (s i).val + 1) G := by
  classical
  obtain ⟨k, t, hzero, hk, ht, -, hprofile⟩ := exists_nonabelian_simple_socle_profile G hrad
  cases k with
  | zero =>
      have h := hzero.mp rfl
      omega
  | succ k =>
      let j : Fin n := ⟨k, by omega⟩
      let s (i : Fin (k + 1)) : Fin n := ⟨t i - 1, by
        have hpos := (ht i).1
        have hle := (ht i).2
        omega⟩
      have hs : (fun i => (s i).val + 1) = t := by
        funext i
        change (t i - 1) + 1 = t i
        have := (ht i).1
        omega
      refine ⟨j, s, ?_⟩
      change HasProductSocleProfile _ (fun i => (s i).val + 1) G
      rw [hs]
      exact hprofile

end Erdos1160

/-- info: 'Erdos1160.exists_nonabelian_simple_socle_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nonabelian_simple_socle_profile

/-- info: 'Erdos1160.radical_free_positive_socle_profile_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.radical_free_positive_socle_profile_cover
