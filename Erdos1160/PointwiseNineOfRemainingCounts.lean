module

public import Erdos1160.PointwiseNineArithmetic

import Erdos1160.FiniteOddPrimePowerSplitCounts
import Erdos1160.OrderFourHundred
import Erdos1160.OrderFourHundredNinetyFive
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.OrderThreeHundredNinetyTwo
import Erdos1160.PrimeSquareProductCounts

/-!
# The remaining counts at exponent nine

The additional Sylow, transfer, and action counts settle nine of the
exceptional orders.
-/

@[expose] public section

namespace Erdos1160

/-- Group orders awaiting individual bounds for the exponent-nine comparison. -/
def pointwiseNineRemainingOrders : Finset ℕ :=
  {264, 270, 280, 288, 294, 300, 306, 315, 320, 324, 336, 350,
   360, 380, 384, 396, 420, 432, 448, 450, 480, 486, 504}

private theorem pointwise_nine_remaining_orders_eq :
    pointwiseNineExceptionalOrders \ {351, 375, 392, 400, 405, 441, 484, 495, 500} =
      pointwiseNineRemainingOrders := by
  decide +kernel

/-- The remaining counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_remaining_counts
    (hcounts : ∀ n ∈ pointwiseNineRemainingOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_exceptional_counts _ hn hnm hm
  intro k hk
  by_cases h351 : k = 351
  · rw [h351]; exact g_three_hundred_fifty_one_le.trans (by decide)
  by_cases h375 : k = 375
  · rw [h375]; exact g_three_hundred_seventy_five_le.trans (by decide)
  by_cases h392 : k = 392
  · rw [h392]; exact g_three_hundred_ninety_two_le.trans (by decide)
  by_cases h400 : k = 400
  · rw [h400]; exact g_four_hundred_le.trans (by decide)
  by_cases h405 : k = 405
  · rw [h405]; exact g_four_hundred_five_le.trans (by decide)
  by_cases h441 : k = 441
  · rw [h441]; exact g_four_hundred_forty_one_le.trans (by decide)
  by_cases h484 : k = 484
  · rw [h484]; exact g_four_hundred_eighty_four_le.trans (by decide)
  by_cases h495 : k = 495
  · rw [h495]; exact g_four_hundred_ninety_five_le.trans (by decide)
  by_cases h500 : k = 500
  · rw [h500]; exact g_five_hundred_le.trans (by decide)
  apply hcounts k
  rw [← pointwise_nine_remaining_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h351, h375, h392, h400, h405, h441, h484, h495, h500]⟩

/--
info: 'Erdos1160.pointwise_le_nine_of_remaining_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_remaining_counts

end Erdos1160
