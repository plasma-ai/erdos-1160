module

public import Erdos1160.SimpleOrderSixty
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
# Orders and field isomorphisms for two-dimensional projective special linear groups
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private theorem card_rootsOfUnity_two_finite_field (F : Type*) [Field F] [Finite F] :
    Nat.card (rootsOfUnity 2 F) = 1 + Nat.card F % 2 := by
  let Z := rootsOfUnity 2 F
  have hF : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < Nat.card Z := Nat.card_pos
  have hle : Nat.card Z ≤ 2 := card_rootsOfUnity F 2
  have hu : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  by_cases he : 2 ∣ Nat.card F - 1
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 2 (hu.symm ▸ he)
    have hxZ : x ∈ Z := (mem_rootsOfUnity 2 x).mpr (hx ▸ pow_orderOf_eq_one x)
    have hxdiv := Z.orderOf_dvd_natCard hxZ
    rw [hx] at hxdiv
    change Nat.card Z = _
    omega
  · have hdiv : Nat.card Z ∣ Nat.card F - 1 := hu ▸ Z.card_subgroup_dvd_card
    have hne : Nat.card Z ≠ 2 := fun hz => he (hz ▸ hdiv)
    change Nat.card Z = _
    omega

/-- The denominator is one for fields of even cardinality and two for
fields of odd cardinality. The multiplicative formula avoids division. -/
theorem card_projective_linear_two_mul_denominator (F : Type*) [Field F] [Finite F] :
    Nat.card PSL(2, F) * (1 + Nat.card F % 2) = Nat.card F * ((Nat.card F) ^ 2 - 1) := by
  classical
  let := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hs : Nat.card SL(2, F) = q * (q ^ 2 - 1) := by
    rw [Matrix.card_SL_field (𝔽 := F) 2, Fin.prod_univ_two]
    simp only [← Nat.card_eq_fintype_card, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    change (q ^ 2 - 1) * (q ^ 2 - q) / (q - 1) = q * (q ^ 2 - 1)
    have hsub : q ^ 2 - q = (q - 1) * q := by rw [pow_two, Nat.sub_mul, one_mul]
    rw [hsub, show (q ^ 2 - 1) * ((q - 1) * q) = (q * (q ^ 2 - 1)) * (q - 1) by ac_rfl,
      Nat.mul_div_cancel _ (by omega)]
  have hc : Nat.card (Subgroup.center SL(2, F)) = 1 + q % 2 := by
    have h := Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
      (R := F) (0 : Fin 2)).toEquiv
    rw [Fintype.card_fin] at h
    exact h.trans (card_rootsOfUnity_two_finite_field F)
  calc
    _ = Nat.card PSL(2, F) * Nat.card (Subgroup.center SL(2, F)) := by rw [hc]
    _ = Nat.card SL(2, F) := (Subgroup.center SL(2, F)).card_eq_card_quotient_mul_card_subgroup.symm
    _ = _ := hs

/-- Isomorphic coefficient fields induce isomorphic projective groups. -/
noncomputable def projectiveLinearTwoEquivOfFieldEquiv
    {F K : Type*} [Field F] [Field K] (e : F ≃+* K) : PSL(2, F) ≃* PSL(2, K) := by
  let forward : SL(2, F) →* SL(2, K) := Matrix.SpecialLinearGroup.map e.toRingHom
  let backward : SL(2, K) →* SL(2, F) := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  let t : SL(2, F) ≃* SL(2, K) :=
    { forward with
      invFun := backward
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.symm_apply_apply (A i j)
      right_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.apply_symm_apply (A i j) }
  exact QuotientGroup.congr _ _ t (Subgroup.map_center_eq t)

/-- Fields of the same finite cardinality give the same projective group
type, independently of the representation chosen for each field. -/
theorem nonempty_projectiveLinearTwoEquiv_of_field_card_eq
    {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (h : Nat.card F = Nat.card K) : Nonempty (PSL(2, F) ≃* PSL(2, K)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  have h' : Fintype.card F = Fintype.card K := by simpa only [← Nat.card_eq_fintype_card] using h
  exact ⟨projectiveLinearTwoEquivOfFieldEquiv (FiniteField.ringEquivOfCardEq h')⟩

/-- Field sizes four and five both yield the alternating group on five points. -/
theorem projectiveLinearTwo_equiv_alternating_five
    (F : Type*) [Field F] [Finite F] (hF : Nat.card F = 4 ∨ Nat.card F = 5) :
    Nonempty (PSL(2, F) ≃* alternatingGroup (Fin 5)) := by
  let : IsSimpleGroup PSL(2, F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by omega)
  apply mulEquiv_alternating_five_of_simple_sixty
  have h := card_projective_linear_two_mul_denominator F
  rcases hF with hq | hq <;> rw [hq] at h <;> omega

end Erdos1160

/-- info: 'Erdos1160.card_projective_linear_two_mul_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_projective_linear_two_mul_denominator

/-- info: 'Erdos1160.projectiveLinearTwo_equiv_alternating_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.projectiveLinearTwo_equiv_alternating_five
