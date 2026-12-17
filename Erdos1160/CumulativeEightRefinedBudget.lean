module

public import Erdos1160.CumulativeEightBudget
public import Erdos1160.OrderOneHundredSixtyTwoSharp
public import Erdos1160.OrderTwoFiftySixRetainedClassTwo
public import Erdos1160.StrictSevenUpperBound
import all Erdos1160.CumulativeEightBudget
import Erdos1160.OrderOneFortySevenSharp
import Erdos1160.OrderOneTwentyFiveCount

/-!
# The remaining count budget for the strict exponent-eight comparison
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders requiring further bounds for the refined cumulative budget. -/
def cumulativeEightResidualOrders : Finset ℕ :=
  {144, 160, 168, 192, 196, 200, 216, 224, 240, 243}

set_option maxRecDepth 4096 in
/-- The established charges outside order 64 and the exceptional subtotal are
at most 9,940. The combined count must fit strictly below the dyadic gap. -/
theorem cumulative_eight_of_refined_gap_budget
    (h : g 64 + (∑ n ∈ cumulativeEightResidualOrders, g n) + 9940 < g 256 - g 128) :
    ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) := by
  apply cumulative_lt_of_without_predecessor_lt (m := 8) (by decide)
  have hexceptional : pointwiseEightExceptionalOrders =
      cumulativeEightKnownExceptionalOrders ∪ ({147, 162, 250} ∪ cumulativeEightResidualOrders) := by
    decide +kernel
  have hdisjoint : Disjoint cumulativeEightKnownExceptionalOrders
      ({147, 162, 250} ∪ cumulativeEightResidualOrders) := by decide +kernel
  have hdisjoint' : Disjoint ({147, 162, 250} : Finset ℕ) cumulativeEightResidualOrders := by decide +kernel
  have hsubset : pointwiseEightExceptionalOrders ⊆ Ico 129 256 := by decide +kernel
  have hfilter : (Ico 129 256).filter (fun n => ¬ n ∉ pointwiseEightExceptionalOrders) =
      pointwiseEightExceptionalOrders := by
    ext n
    simp only [mem_filter, not_not]
    exact ⟨And.right, fun hn => ⟨hsubset hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (Ico 129 256)
    (fun n => n ∉ pointwiseEightExceptionalOrders) g
  rw [hfilter, hexceptional, sum_union hdisjoint, sum_union hdisjoint'] at hsplit
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have hp := cumulative_seven_without_predecessor_le_1413
  have hregular := cumulative_eight_ordinary_upper_half_le
  rw [hexceptional] at hregular
  have hknown := cumulative_eight_known_exceptional_le
  have h147 := g_one_hundred_forty_seven_le_ten
  have h162 := g_one_hundred_sixty_two_le_960
  have h250 := g_two_hundred_fifty_le_640
  rw [show 8 = 7 + 1 by decide, cumulativeWithoutPredecessor_succ (by decide)]
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub]
  apply lt_of_le_of_lt _ h
  clear h
  omega

/-- The order-64 contribution and the exceptional subtotal have a combined
budget of 13,684 under the verified dyadic gap lower bound. -/
theorem cumulative_eight_of_refined_combined_budget
    (h : g 64 + (∑ n ∈ cumulativeEightResidualOrders, g n) ≤ 13684) :
    ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) := by
  apply cumulative_eight_of_refined_gap_budget
  have hgap := Higman.order_two_fifty_six_retained_higman_le_dyadic_gap
  omega

/-- The established order-64 count leaves a budget of 12,616 across the ten
remaining orders. -/
theorem cumulative_eight_of_refined_residual_budget
    (h : ∑ n ∈ cumulativeEightResidualOrders, g n ≤ 12616) :
    ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) :=
  cumulative_eight_of_refined_combined_budget (Nat.add_le_add g_sixty_four_le_1068 h)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eight_of_refined_residual_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eight_of_refined_residual_budget
