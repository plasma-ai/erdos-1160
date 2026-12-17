module

public import Erdos1160.CumulativeElevenResidualBudget
public import Erdos1160.Order1600Count
public import Erdos1160.Order1728Count

/-!
# The order-1600 and order-1728 contributions at exponent eleven
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The upper-half orders still needed after applying the new counts at 1600 and 1728. -/
def cumulativeElevenOutstandingWithout1600And1728 : Finset ℕ :=
  cumulativeElevenOutstandingOrders \ {1600, 1728}

/-- The two verified order counts give the upper-half budget from the
remaining orders. -/
theorem cumulative_eleven_other_upper_le_without_1600_and_1728
    (h : ∑ n ∈ cumulativeElevenOutstandingWithout1600And1728, g n ≤ 501421055700358) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  have hcap : (∑ n ∈ ({1600, 1728} : Finset ℕ), g n) ≤ 10673004615452 := by
    rw [sum_insert (by decide : 1600 ∉ ({1728} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add g_order1600_le g_order1728_le
  exact cumulative_eleven_other_upper_le_of_outstanding_orders
    (sum_g_le_add_of_sdiff (s := cumulativeElevenOutstandingOrders) (t := {1600, 1728}) h hcap)

/-- The two new order counts leave 501421055700358 for the other outstanding orders. -/
theorem cumulative_eleven_of_prefix_and_outstanding_without_1600_and_1728
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 164515763598358)
    (h : ∑ n ∈ cumulativeElevenOutstandingWithout1600And1728, g n ≤ 501421055700358) :
    ∑ n ∈ Ico 1 2048, g n < g 2048 :=
  cumulative_eleven_of_loose_count_bounds hprefix order1536_le_two_pow49
    (cumulative_eleven_other_upper_le_without_1600_and_1728 h)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_of_prefix_and_outstanding_without_1600_and_1728' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_prefix_and_outstanding_without_1600_and_1728
