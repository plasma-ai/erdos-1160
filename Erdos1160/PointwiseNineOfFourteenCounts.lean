module

public import Erdos1160.PointwiseNineOfSeventeenCounts

import Erdos1160.OrderFourHundredFifty
import Erdos1160.OrderTwoHundredEighty
import Erdos1160.OrderTwoNinetyFourCount

/-!
# Fourteen counts for the exponent-nine comparison

The order-280, order-294, and order-450 counts settle three more orders.
-/

@[expose] public section

namespace Erdos1160

/-- The fourteen orders remaining in the exponent-nine comparison. -/
def pointwiseNineFourteenOrders : Finset ℕ :=
  {264, 288, 300, 315, 320, 324, 336, 360, 384, 396, 420, 432, 480, 504}

private theorem pointwise_nine_fourteen_orders_eq :
    pointwiseNineSeventeenOrders \ {280, 294, 450} = pointwiseNineFourteenOrders := by
  decide +kernel

/-- The remaining fourteen counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_fourteen_counts
    (hcounts : ∀ n ∈ pointwiseNineFourteenOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_seventeen_counts _ hn hnm hm
  intro k hk
  by_cases h280 : k = 280
  · rw [h280]; exact g_two_hundred_eighty_le.trans (by decide)
  by_cases h294 : k = 294
  · rw [h294]; exact g_two_hundred_ninety_four_le_640.trans (by decide)
  by_cases h450 : k = 450
  · rw [h450]; exact g_four_hundred_fifty_le.trans (by decide)
  apply hcounts k
  rw [← pointwise_nine_fourteen_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h280, h294, h450]⟩

/--
info: 'Erdos1160.pointwise_le_nine_of_fourteen_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_fourteen_counts

end Erdos1160
