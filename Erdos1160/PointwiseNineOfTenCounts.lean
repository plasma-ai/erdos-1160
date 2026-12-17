module

public import Erdos1160.PointwiseNineOfFourteenCounts

import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderThreeHundred
import Erdos1160.OrderThreeHundredFifteen
import Erdos1160.OrderThreeHundredNinetySix

/-!
# Ten counts for the exponent-nine comparison

Sylow actions, transfer, and complement counts settle four more
of the exceptional orders.
-/

@[expose] public section

namespace Erdos1160

/-- The ten orders remaining in the exponent-nine comparison. -/
def pointwiseNineTenOrders : Finset ℕ :=
  {264, 288, 320, 324, 336, 360, 384, 432, 480, 504}

private theorem pointwise_nine_ten_orders_eq :
    pointwiseNineFourteenOrders \ {300, 315, 396, 420} = pointwiseNineTenOrders := by
  decide +kernel

/-- The remaining ten counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_ten_counts
    (hcounts : ∀ n ∈ pointwiseNineTenOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_fourteen_counts _ hn hnm hm
  intro k hk
  by_cases h300 : k = 300
  · rw [h300]; exact g_three_hundred_le.trans (by decide)
  by_cases h315 : k = 315
  · rw [h315]; exact g_three_hundred_fifteen_le.trans (by decide)
  by_cases h396 : k = 396
  · rw [h396]; exact g_three_hundred_ninety_six_le.trans (by decide)
  by_cases h420 : k = 420
  · rw [h420]; exact g_four_hundred_twenty_le.trans (by decide)
  apply hcounts k
  rw [← pointwise_nine_ten_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h300, h315, h396, h420]⟩

/--
info: 'Erdos1160.pointwise_le_nine_of_ten_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_ten_counts

end Erdos1160
