module

public import Erdos1160.BinaryArraySupport
public import Erdos1160.HigmanBinaryRankTwoArrays
public import Erdos1160.HigmanJacobiRankTwoSupported
public import Erdos1160.HigmanJointTwoScalarCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases

/-!
# Two Jacobi constraints for the order-four rank-two charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def exteriorRankTwoAction {d k : ℕ} (A : Fin d → Fin k → ZMod 2) : Prop :=
  HasBinaryArrayRankAtMostTwo A ∧ ∃ (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A i j ≠ 0

private def supportedRankTwoAction {d k : ℕ} (A : Fin d → Fin k → ZMod 2) : Prop :=
  HasBinaryArraySupport d 2 A ∧ ∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ A i j ≠ 0

private theorem rankTwoAction_cases {d k : ℕ} {A : Fin d → Fin k → ZMod 2}
    (hr : HasBinaryArrayRankAtMostTwo A) :
    exteriorRankTwoAction A ∨ supportedRankTwoAction A ∨ HasBinaryArraySupport 2 2 A := by
  by_cases hext : ∃ (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A i j ≠ 0
  · exact Or.inl ⟨hr, hext⟩
  have hcol (i : Fin d) (j : Fin k) (hj : 2 ≤ j.val) : A i j = 0 := by
    by_contra hn
    exact hext ⟨i, j, hj, hn⟩
  by_cases hrow : ∃ (i : Fin d) (j : Fin k), 2 ≤ i.val ∧ A i j ≠ 0
  · refine Or.inr (Or.inl ⟨?_, hrow⟩)
    intro i j h
    exact hcol i j (h.resolve_left (not_le_of_gt i.isLt))
  · refine Or.inr (Or.inr ?_)
    intro i j h
    rcases h with hi | hj
    · by_contra hne
      exact hrow ⟨i, j, hi, hne⟩
    · exact hcol i j hj

private theorem card_exteriorRankTwoAction_le (d k : ℕ) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // exteriorRankTwoAction A} ≤ 2 ^ (2 * (d + k)) := by
  let f (A : {A : Fin d → Fin k → ZMod 2 // exteriorRankTwoAction A}) :
      {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A} := ⟨A.val, A.property.1⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun q : {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A} => q.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans (card_binaryRankAtMostTwoArray_le d k)

private theorem card_supportedRankTwoAction_le (d k : ℕ) (hk : 2 ≤ k) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // supportedRankTwoAction A} ≤ 2 ^ (d * 2) := by
  let f (A : {A : Fin d → Fin k → ZMod 2 // supportedRankTwoAction A}) :
      {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport d 2 A} := ⟨A.val, A.property.1⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun q : {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport d 2 A} => q.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans (card_binaryArrays_with_support_le le_rfl hk)

private theorem zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a).resolve_left ha

private theorem restrictedJacobi_rank_of_supportedRankTwoAction {d k : ℕ} (hk : 2 ≤ k)
    (A : Fin d → Fin k → ZMod 2) (hA : supportedRankTwoAction A) :
    2 * (d - 3) ≤ Module.finrank (ZMod 2) ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
      (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range := by
  obtain ⟨hs, i, j, hi, hj⟩ := hA
  have hjlt : j.val < 2 := by
    by_contra! hn
    exact hj (hs i j (Or.inr hn))
  apply two_mul_sub_three_le_finrank_range_restrictedJacobi hk (scalarArrayPairing A) i hi
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
  · exact Or.inl (by simpa [show j = ⟨0, by omega⟩ from Fin.ext h] using hj)
  · exact Or.inr (by simpa [show j = ⟨1, by omega⟩ from Fin.ext h] using hj)

/-- The two Jacobi equations leave three contributions according to the
support of the second scalar action. -/
theorem gWith_jointRankTwoFourChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    let D := d * (d + 1) / 2
    let S := d.choose 3 - (d - 2).choose 3
    gWith (HasJointTwoScalarChart d hk HasBinaryArrayRankAtMostTwo) (2 ^ ((2 + k) + d)) ≤
      2 ^ (k * D - S - (d - 1).choose 2 + 2 * D + 2 * k + 2 * (d + k)) +
      2 ^ (k * D - S - 2 * (d - 3) + 2 * D + 2 * k + d * 2) +
      2 ^ (k * D - S + 2 * D + 2 * k + 4) := by
  dsimp only
  let Q : Fin 3 → FiniteGrp.{0} → Prop := ![HasJointTwoScalarChart d hk exteriorRankTwoAction,
    HasJointTwoScalarChart d hk supportedRankTwoAction,
    HasJointTwoScalarChart d hk (HasBinaryArraySupport 2 2)]
  have hsum := gWith_le_sum_of_order_cover Q
    (P := HasJointTwoScalarChart d hk HasBinaryArrayRankAtMostTwo) (n := 2 ^ ((2 + k) + d))
    (by
      rintro G _ ⟨c, hrel, hChart⟩
      obtain ⟨hdia, hA, hJ⟩ := hrel
      rcases rankTwoAction_cases hA with h | h | h
      · exact ⟨0, c, ⟨hdia, h, hJ⟩, hChart⟩
      · exact ⟨1, c, ⟨hdia, h, hJ⟩, hChart⟩
      · exact ⟨2, c, ⟨hdia, h, hJ⟩, hChart⟩)
  have h₀ := gWith_jointTwoScalarChart_exterior_le hd hk exteriorRankTwoAction
    (card_exteriorRankTwoAction_le d k)
    (by
      rintro A ⟨_, i, j, hj, h⟩
      exact ⟨i, j, hj, zmod_two_eq_one_of_ne_zero h⟩)
  have h₁ := gWith_jointTwoScalarChart_le hd hk supportedRankTwoAction
    (card_supportedRankTwoAction_le d k hk) (restrictedJacobi_rank_of_supportedRankTwoAction hk)
  have h₂ := gWith_jointTwoScalarChart_le hd hk (HasBinaryArraySupport 2 2)
    (card_binaryArrays_with_support_le hd hk) (s := 0) (fun _ _ => Nat.zero_le _)
  rw [Fin.sum_univ_three] at hsum
  have h₂' : gWith (Q 2) (2 ^ ((2 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - 2).choose 3) +
        2 * (d * (d + 1) / 2) + 2 * k + 4) := by
    change gWith (HasJointTwoScalarChart d hk (HasBinaryArraySupport 2 2)) (2 ^ ((2 + k) + d)) ≤ _
    simpa only [Nat.sub_zero, show (2 : ℕ) * 2 = 4 by decide] using h₂
  exact hsum.trans (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂')

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_jointRankTwoFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_jointRankTwoFourChart_le
