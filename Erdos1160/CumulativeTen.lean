module

public import Erdos1160.CumulativeTenRemainingOrders

import Erdos1160.EarlyCumulativeBudgets
import Erdos1160.Order720Count
import Erdos1160.OrderOneThousandEight

/-!
# The strict cumulative comparison at exponent ten
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The contribution below order 1024 with order 512 omitted. -/
theorem cumulativeWithoutPredecessor_ten_le : cumulativeWithoutPredecessor 10 ≤ 47595033716 := by
  apply cumulativeWithoutPredecessor_ten_le_of_two_remaining
  have horders : cumulativeTenRemainingOrders = {720, 1008} := by decide +kernel
  rw [horders, sum_insert (by decide), sum_singleton]
  exact (Nat.add_le_add g_order720_le g_one_thousand_eight_le).trans (by decide)

/-- The group count at order 1024 exceeds the sum of the counts at all smaller positive orders. -/
theorem cumulative_ten_lt_proved : ∑ n ∈ Ico 1 (2 ^ 10), g n < g (2 ^ 10) :=
  cumulative_of_early_count_bound (by decide) (by decide) cumulativeWithoutPredecessor_ten_le

end Erdos1160

/-- info: 'Erdos1160.cumulativeWithoutPredecessor_ten_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulativeWithoutPredecessor_ten_le

/-- info: 'Erdos1160.cumulative_ten_lt_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_lt_proved
