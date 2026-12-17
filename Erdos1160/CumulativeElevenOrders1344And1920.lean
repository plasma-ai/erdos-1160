module

public import Erdos1160.CumulativeElevenOrders1600And1728
public import Erdos1160.Order1344Count
public import Erdos1160.Order1920Count

/-!
# The order-1344 and order-1920 contributions at exponent eleven
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The orders still needed after applying the counts at 1344, 1600, 1728, and 1920. -/
def cumulativeElevenOutstandingWithoutFourMixedOrders : Finset ℕ :=
  cumulativeElevenOutstandingWithout1600And1728 \ {1344, 1920}

/-- The four order counts leave 385351606224170 for the other outstanding orders. -/
theorem cumulative_eleven_other_upper_le_without_four_mixed_orders
    (h : ∑ n ∈ cumulativeElevenOutstandingWithoutFourMixedOrders, g n ≤ 385351606224170) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  have hcap : (∑ n ∈ ({1344, 1920} : Finset ℕ), g n) ≤ 116069449476188 := by
    rw [sum_insert (by decide : 1344 ∉ ({1920} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add g_order1344_le g_order1920_le
  exact cumulative_eleven_other_upper_le_without_1600_and_1728
    (sum_g_le_add_of_sdiff (s := cumulativeElevenOutstandingWithout1600And1728)
      (t := {1344, 1920}) h hcap)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_other_upper_le_without_four_mixed_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_other_upper_le_without_four_mixed_orders
