module

public import Erdos1160.HigmanClassTwoContribution
public import Erdos1160.HigmanClassTwoEffective

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

theorem class_two_split_bound_le_eval (a : ℕ) :
    (∑ d ∈ Finset.range (a + 1), quadraticKernelSumBound d (a - d) / glCard d) ≤
      centralElementarySquareBoundEval a := by
  unfold centralElementarySquareBoundEval quadraticKernelSumBound quadraticNonidentityKernelBound
  simp only [gaussProduct_eq_gaussCard]
  apply Finset.sum_le_sum
  intro d _
  apply Nat.div_le_div_right
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  exact min_le_min_left _ (min_le_right _ _)

/-- For exponents from 8 through 12, the weighted class-two count is below the group count two powers later. -/
theorem weighted_central_elementary_square_count_lt_small (a : ℕ) (ha : 8 ≤ a) (hA : a ≤ 12) :
    2 ^ a * gWith (fun G => HasCentralElementarySquares G) (2 ^ a) < g (2 ^ (a + 2)) := by
  have h := (central_elementary_square_count_le_split_bound a).trans (class_two_split_bound_le_eval a)
  exact ((Nat.mul_le_mul_left (2 ^ a) h).trans_lt (weighted_classTwo_eval_lt_higman_small a ha hA)).trans_le
    (higmanLowerBoundEval_le (a + 2))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_central_elementary_square_count_lt_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_central_elementary_square_count_lt_small
