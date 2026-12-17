module

public import Erdos1160.PointwiseNineOfEightCounts

import Erdos1160.OrderFourHundredEighty
import Erdos1160.OrderFourHundredThirtyTwo
import Erdos1160.OrderThreeHundredSixty
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.OrderThreeHundredTwenty
import Erdos1160.OrderThreeHundredTwentyFour
import Erdos1160.OrderTwoHundredEightyEight

/-!
# The remaining order for the exponent-nine comparison

The checked bounds at orders 288, 320, 324, 336, 360, 432 and 480 leave only order 384.
-/

@[expose] public section

namespace Erdos1160

/-- The order-384 count suffices for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_order_three_hundred_eighty_four
    (h384 : g 384 ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_eight_counts _ hn hnm hm
  intro k hk
  by_cases h288 : k = 288
  · rw [h288]; exact g_two_hundred_eighty_eight_le.trans (by decide)
  by_cases h320 : k = 320
  · rw [h320]; exact g_three_hundred_twenty_le.trans (by decide)
  by_cases h324 : k = 324
  · rw [h324]; exact g_three_hundred_twenty_four_le.trans (by decide)
  by_cases h336 : k = 336
  · rw [h336]; exact g_three_hundred_thirty_six_le.trans (by decide)
  by_cases h360 : k = 360
  · rw [h360]; exact g_three_hundred_sixty_le.trans (by decide)
  by_cases h432 : k = 432
  · rw [h432]; exact g_four_hundred_thirty_two_le.trans (by decide)
  by_cases h480 : k = 480
  · rw [h480]; exact g_four_hundred_eighty_le.trans (by decide)
  have hk' : k = 384 := by
    simpa [pointwiseNineEightOrders, h288, h320, h324, h336, h360, h432, h480] using hk
  rw [hk']
  exact h384

/--
info: 'Erdos1160.pointwise_le_nine_of_order_three_hundred_eighty_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_order_three_hundred_eighty_four

end Erdos1160
