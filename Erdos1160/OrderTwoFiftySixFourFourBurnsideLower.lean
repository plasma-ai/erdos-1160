module

public import Erdos1160.OrderOneTwentyEightInvolutionLower

import Erdos1160.HigmanSpanningCount
import all Erdos1160.OrderOneTwentyEightInvolutionLower

/-!
# A lower bound for order-256 Higman classes with four generators

Two conjugacy classes of involutions contribute to the quadratic Burnside
sum for a four-dimensional square subgroup.
-/

@[expose] public section

namespace Erdos1160.Higman

private theorem identity_four_four_count :
    53743987 ≤ Nat.card (InvariantQuadraticKernel 4 4 (AddEquiv.refl _)) := by
  classical
  have h := card_identity_invariant_quadratic_kernel_mul 4 4
  have hfull : (∏ i : Fin 4, (2 ^ (4 * (4 + 1) / 2) - 2 ^ i.val)) = 1083478777920 :=
    by decide +kernel
  rw [card_spanning_eq_prod 4 4 (by decide), hfull, show glCard 4 = 20160 by decide +kernel] at h
  omega

private theorem single_swap_four_four_count (A : SourceAut) (hA : conjugateToSwap binarySwapOne A) :
    84723 ≤ Nat.card (InvariantQuadraticKernel 4 4 A) := by
  have h := card_invariantQuadraticKernel_succ_lower_of_squareZero A 3
    (displacement_range_le_ker_of_conjugateToSwap (by unfold Function.Involutive; decide +kernel) hA)
  dsimp only at h
  rw [(quadratic_displacement_rank_eq_of_isConj hA).trans quadratic_rank_binarySwapOne] at h
  norm_num at h
  rw [gaussCard_eq_product_div (by decide : 4 ≤ 7), gaussCard_one_eq (by decide : 1 ≤ 3),
    gaussCard_three_eq (by decide : 3 ≤ 7), gaussCard_three_eq (by decide : 3 ≤ 6)] at h
  norm_num [Fin.prod_univ_succ, glCard] at h
  exact h

private theorem double_swap_four_four_count (A : SourceAut) (hA : conjugateToSwap binarySwapTwo A) :
    19251 ≤ Nat.card (InvariantQuadraticKernel 4 4 A) := by
  have h := card_invariantQuadraticKernel_succ_lower_of_squareZero A 3
    (displacement_range_le_ker_of_conjugateToSwap (by unfold Function.Involutive; decide +kernel) hA)
  dsimp only at h
  rw [(quadratic_displacement_rank_eq_of_isConj hA).trans quadratic_rank_binarySwapTwo] at h
  norm_num at h
  rw [gaussCard_eq_product_div (by decide : 4 ≤ 6), gaussCard_one_eq (by decide : 1 ≤ 4),
    gaussCard_three_eq (by decide : 3 ≤ 6), gaussCard_three_eq (by decide : 3 ≤ 5)] at h
  norm_num [Fin.prod_univ_succ, glCard] at h
  exact h

open Classical in
/-- The dimension-four Higman families give at least 3,308 groups of order 256. -/
theorem order256_higman_four_four_classes_ge_3308 :
    3308 ≤ ((spanning 4 4).image (hclass 4 4)).card := by
  have hsum : 66682612 ≤ quadraticInvariantKernelSum 4 4 := by
    change 53743987 + 105 * 84723 + 210 * 19251 ≤ _
    apply quadraticInvariantKernelSum_lower_of_disjoint
      (conjugateToSwap binarySwapOne) (conjugateToSwap binarySwapTwo)
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapOne] at hr
      omega
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapTwo] at hr
      omega
    · intro A h h'
      have hr := quadratic_displacement_rank_eq_of_isConj h
      have hr' := quadratic_displacement_rank_eq_of_isConj h'
      rw [quadratic_rank_binarySwapOne] at hr
      rw [quadratic_rank_binarySwapTwo] at hr'
      omega
    · rw [card_conjugateToSwap]
      exact card_binarySwapOne_orbit_ge
    · rw [card_conjugateToSwap]
      exact card_binarySwapTwo_orbit_ge
    · exact identity_four_four_count
    · exact single_swap_four_four_count
    · exact double_swap_four_four_count
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 4 4
  rw [show glCard 4 = 20160 by decide +kernel] at hclasses
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order256_higman_four_four_classes_ge_3308' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order256_higman_four_four_classes_ge_3308
