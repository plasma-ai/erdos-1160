module

public import Erdos1160.BinarySwapFiveOrbitCounts
public import Erdos1160.HigmanQuadraticConjugacy
public import Erdos1160.HigmanSpanningCount
public import Erdos1160.OrderOneTwentyEightBurnsideLower
import Mathlib.Tactic.NormNum

/-!
# A lower bound from coordinate involutions in dimension five

The identity and two involution classes give a lower bound on the quadratic
coordinate Burnside sum for groups of order 128.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev SourceAut := AddAut (Fin 5 → ZMod 2)

private def conjugateToSwap (s : Equiv.Perm (Fin 5)) (A : SourceAut) : Prop :=
  IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd (binaryPermAut s))

private theorem card_conjugateToSwap (s : Equiv.Perm (Fin 5)) :
    Nat.card {A // conjugateToSwap s A} = Nat.card (binaryPermOrbitFive s) := by
  let e : SourceAut ≃ Multiplicative SourceAut :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun A => (ConjAct.mem_orbit_conjAct).symm)

private theorem displacement_rank_refl :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv (AddEquiv.refl (Fin 5 → ZMod 2))).toLinearMap -
      LinearMap.id).range = 0 := by
  rw [(quadraticCoordinateEquiv_eq_one_iff _).mpr rfl]
  change Module.finrank (ZMod 2) ((LinearMap.id : (Idx 5 → ZMod 2) →ₗ[ZMod 2] (Idx 5 → ZMod 2)) -
    LinearMap.id).range = 0
  rw [sub_self, LinearMap.range_zero, finrank_bot]

private theorem displacement_range_le_ker {A : SourceAut}
    {s : Equiv.Perm (Fin 5)} (hs : Function.Involutive s) (h : conjugateToSwap s A) :
    let D := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    D.range ≤ D.ker := by
  have h₂ := (show IsConj _ _ from h).pow 2
  rw [binaryPermAut_sq_eq_one hs] at h₂
  exact LinearMap.range_le_ker_iff.mpr
    (quadratic_displacement_comp_self_eq_zero (isConj_one_right.mp h₂.symm))

private theorem single_swap_codim_two_lower (A : SourceAut)
    (hA : conjugateToSwap binarySwapOneFive A) :
    713387 ≤ Nat.card (InvariantQuadraticKernel 5 2 A) := by
  have h := card_invariantQuadraticKernel_succ_lower_of_squareZero A 1
    (displacement_range_le_ker binarySwapOneFive_involutive hA)
  dsimp only at h
  rw [(quadratic_displacement_rank_eq_of_isConj hA).trans quadratic_rank_binarySwapOneFive] at h
  norm_num at h
  rw [gaussCard_two_eq (by decide : 2 ≤ 11), gaussCard_one_eq (by decide : 1 ≤ 4),
    gaussCard_one_eq (by decide : 1 ≤ 11), gaussCard_one_eq (by decide : 1 ≤ 10)] at h
  norm_num at h
  exact h

private theorem double_swap_codim_two_lower (A : SourceAut)
    (hA : conjugateToSwap binarySwapTwoFive A) :
    59563 ≤ Nat.card (InvariantQuadraticKernel 5 2 A) := by
  have h := card_invariantQuadraticKernel_succ_lower_of_squareZero A 1
    (displacement_range_le_ker binarySwapTwoFive_involutive hA)
  dsimp only at h
  rw [(quadratic_displacement_rank_eq_of_isConj hA).trans quadratic_rank_binarySwapTwoFive] at h
  norm_num at h
  rw [gaussCard_two_eq (by decide : 2 ≤ 9), gaussCard_one_eq (by decide : 1 ≤ 6),
    gaussCard_one_eq (by decide : 1 ≤ 9), gaussCard_one_eq (by decide : 1 ≤ 8)] at h
  norm_num at h
  exact h

private theorem identity_card :
    Nat.card (InvariantQuadraticKernel 5 2 (AddEquiv.refl _)) = 178940587 := by
  classical
  have h := card_identity_invariant_quadratic_kernel_mul 5 2
  have hspan : #(spanning 5 2) = 1073643522 := by
    rw [card_spanning_eq_prod 5 2 (by decide)]
    decide +kernel
  rw [show glCard 2 = 6 by decide +kernel, hspan] at h
  apply Nat.eq_of_mul_eq_mul_right (m := 6) (by decide)
  exact h.trans (by decide +kernel)

open Classical in
/-- The order-128 Higman family with five generators and two central coordinates
has at least 90 isomorphism classes. -/
theorem ninety_le_spanning_classes_five_two :
    90 ≤ ((spanning 5 2).image (hclass 5 2)).card := by
  have hsum : 898420672 ≤ quadraticInvariantKernelSum 5 2 := by
    change 178940587 + 465 * 713387 + 6510 * 59563 ≤ _
    apply quadraticInvariantKernelSum_lower_of_disjoint
      (conjugateToSwap binarySwapOneFive) (conjugateToSwap binarySwapTwoFive)
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapOneFive] at hr
      omega
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapTwoFive] at hr
      omega
    · intro A h h'
      have hr := quadratic_displacement_rank_eq_of_isConj h
      have hr' := quadratic_displacement_rank_eq_of_isConj h'
      rw [quadratic_rank_binarySwapOneFive] at hr
      rw [quadratic_rank_binarySwapTwoFive] at hr'
      omega
    · rw [card_conjugateToSwap]
      exact card_binarySwapOneFive_orbit_ge
    · rw [card_conjugateToSwap]
      exact card_binarySwapTwoFive_orbit_ge
    · exact identity_card.ge
    · exact single_swap_codim_two_lower
    · exact double_swap_codim_two_lower
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 5 2
  rw [show glCard 5 = 9999360 by decide +kernel] at hclasses
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.ninety_le_spanning_classes_five_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ninety_le_spanning_classes_five_two
