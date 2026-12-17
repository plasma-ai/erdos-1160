module

public import Erdos1160.PointwiseEightFiveCounts

import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderTwoHundredForty
import Erdos1160.OrderTwoHundredFortyThree

/-!
# One count for the exponent-eight comparison

The remaining group count is at order 192.
-/

@[expose] public section

namespace Erdos1160

/-- The order-192 bound suffices for the comparison through exponent eight. -/
theorem pointwise_le_eight_of_order_one_hundred_ninety_two (h192 : g 192 ≤ 20940)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 8) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_eight_of_five_counts _ hn hnm hm
  intro k hk
  simp only [pointwiseEightFiveOrders, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h
  · rw [h]; exact g_one_hundred_forty_four_le.trans (by decide)
  · rw [h]; exact g_one_hundred_eighty_le.trans (by decide)
  · rwa [h]
  · rw [h]; exact g_two_hundred_forty_le
  · rw [h]; exact g_order243_le.trans (by decide)

/--
info: 'Erdos1160.pointwise_le_eight_of_order_one_hundred_ninety_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_eight_of_order_one_hundred_ninety_two

end Erdos1160
