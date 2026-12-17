module

public import Erdos1160.PointwiseEightOfRemainingCounts

import Erdos1160.OrderOneHundredFifty
import Erdos1160.OrderOneHundredSixty
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderTwoHundred
import Erdos1160.OrderTwoHundredFiftyTwo
import Erdos1160.OrderTwoHundredSixteen
import Erdos1160.OrderTwoHundredTwentyFour
import Erdos1160.PrimeSquareSylowSplitCount

/-!
# Five counts for the exponent-eight comparison

The normal subgroup and Sylow action bounds settle nine more orders.
The comparison through exponent eight reduces to the five indicated counts.
-/

@[expose] public section

namespace Erdos1160

/-- The five orders remaining in the exponent-eight comparison. -/
def pointwiseEightFiveOrders : Finset ℕ := {144, 180, 192, 240, 243}

private theorem pointwise_eight_five_orders_eq :
    pointwiseEightRemainingOrders \ {150, 160, 168, 196, 200, 216, 224, 225, 252} =
      pointwiseEightFiveOrders := by
  decide +kernel

/-- Five upper bounds suffice for the pointwise comparison through exponent eight. -/
theorem pointwise_le_eight_of_five_counts
    (hcounts : ∀ n ∈ pointwiseEightFiveOrders, g n ≤ 20940)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 8) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_eight_of_remaining_counts _ hn hnm hm
  intro k hk
  by_cases h150 : k = 150
  · rw [h150]; exact g_one_hundred_fifty_le.trans (by decide)
  by_cases h160 : k = 160
  · rw [h160]; exact g_one_hundred_sixty_le.trans (by decide)
  by_cases h168 : k = 168
  · rw [h168]; exact g_one_hundred_sixty_eight_le.trans (by decide)
  by_cases h196 : k = 196
  · rw [h196]; exact g_one_hundred_ninety_six_le.trans (by decide)
  by_cases h200 : k = 200
  · rw [h200]; exact g_two_hundred_le.trans (by decide)
  by_cases h216 : k = 216
  · rw [h216]; exact g_two_hundred_sixteen_le.trans (by decide)
  by_cases h224 : k = 224
  · rw [h224]; exact g_two_hundred_twenty_four_le.trans (by decide)
  by_cases h225 : k = 225
  · rw [h225]; exact g_two_hundred_twenty_five_le.trans (by decide)
  by_cases h252 : k = 252
  · rw [h252]; exact g_two_hundred_fifty_two_le.trans (by decide)
  apply hcounts k
  rw [← pointwise_eight_five_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h150, h160, h168, h196, h200, h216, h224, h225, h252]⟩

/--
info: 'Erdos1160.pointwise_le_eight_of_five_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_eight_of_five_counts

end Erdos1160
