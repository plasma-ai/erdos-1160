module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.CumulativeTenAdditionalCounts

/-!
# The remaining counts for the strict comparison at exponent ten
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The verified upper-half counts leave the prefix below 512 and the
subtotal at 21 further orders in the exponent-ten allowance. -/
theorem cumulativeWithoutPredecessor_ten_le_of_residual_budget
    (h : cumulativeWithoutPredecessor 9 + g 256 +
      (∑ n ∈ cumulativeTenOutstandingOrders, g n) ≤ 42250809415) :
    cumulativeWithoutPredecessor 10 ≤ 47595033716 := by
  let earlier := cumulativeWithoutPredecessor 9 + g 256
  let residual := ∑ n ∈ cumulativeTenOutstandingOrders, g n
  have hupper := cumulative_ten_upper_half_le.trans
    (Nat.add_le_add_left cumulative_ten_upper_half_residual_le_of_checked_counts 17374582)
  have hrotate (a b c d : ℕ) : a + (b + (c + d)) = (a + d) + (b + c) := by omega
  calc
    _ = earlier + ∑ n ∈ Ico 513 1024, g n := by
      simpa only [earlier, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] using
        (cumulativeWithoutPredecessor_succ (m := 9) (by decide))
    _ ≤ earlier + (17374582 + (5326849719 + residual)) := Nat.add_le_add_left hupper _
    _ = (earlier + residual) + (17374582 + 5326849719) := hrotate _ _ _ _
    _ ≤ 42250809415 + (17374582 + 5326849719) := Nat.add_le_add_right h _
    _ = _ := by decide

end Erdos1160

/-- info: 'Erdos1160.cumulativeWithoutPredecessor_ten_le_of_residual_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulativeWithoutPredecessor_ten_le_of_residual_budget
