module

public import Erdos1160.PointwiseNineOfTenCounts

import Erdos1160.OrderFiveHundredFour
import Erdos1160.OrderTwoHundredSixtyFour

/-!
# Eight counts for the exponent-nine comparison

The order-264 and order-504 estimates settle two more exceptional orders.
-/

@[expose] public section

namespace Erdos1160

/-- The eight orders remaining in the exponent-nine comparison. -/
def pointwiseNineEightOrders : Finset ℕ :=
  {288, 320, 324, 336, 360, 384, 432, 480}

private theorem pointwise_nine_eight_orders_eq :
    pointwiseNineTenOrders \ {264, 504} = pointwiseNineEightOrders := by
  decide +kernel

/-- The remaining eight counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_eight_counts
    (hcounts : ∀ n ∈ pointwiseNineEightOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_ten_counts _ hn hnm hm
  intro k hk
  by_cases h264 : k = 264
  · rw [h264]; exact g_two_hundred_sixty_four_le.trans (by decide)
  by_cases h504 : k = 504
  · rw [h504]; exact g_five_hundred_four_le
  apply hcounts k
  rw [← pointwise_nine_eight_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h264, h504]⟩

/--
info: 'Erdos1160.pointwise_le_nine_of_eight_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_eight_counts

end Erdos1160
