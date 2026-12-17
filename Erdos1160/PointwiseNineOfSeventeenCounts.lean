module

public import Erdos1160.PointwiseNineOfRemainingCounts

import Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFourHundredEightySix
import Erdos1160.OrderFourHundredFortyEight
import Erdos1160.TwiceCentralPrimePowerOrder

/-!
# Seventeen counts for the exponent-nine comparison

The additional transfer, Sylow obstruction, and involution counts settle
six more orders.
-/

@[expose] public section

namespace Erdos1160

/-- The seventeen orders remaining in the exponent-nine comparison. -/
def pointwiseNineSeventeenOrders : Finset ℕ :=
  {264, 280, 288, 294, 300, 315, 320, 324, 336,
   360, 384, 396, 420, 432, 450, 480, 504}

private theorem pointwise_nine_seventeen_orders_eq :
    pointwiseNineRemainingOrders \ {270, 306, 350, 380, 448, 486} = pointwiseNineSeventeenOrders := by
  decide +kernel

/-- The remaining seventeen counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_seventeen_counts
    (hcounts : ∀ n ∈ pointwiseNineSeventeenOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_nine_of_remaining_counts _ hn hnm hm
  intro k hk
  by_cases h270 : k = 270
  · rw [h270]; exact g_two_hundred_seventy_le.trans (by decide)
  by_cases h306 : k = 306
  · rw [h306]; exact g_three_hundred_six_le.trans (by decide)
  by_cases h350 : k = 350
  · rw [h350]; exact g_three_hundred_fifty_le.trans (by decide)
  by_cases h380 : k = 380
  · rw [h380]; exact g_three_hundred_eighty_le.trans (by decide)
  by_cases h448 : k = 448
  · rw [h448]; exact g_four_hundred_forty_eight_le.trans (by decide)
  by_cases h486 : k = 486
  · rw [h486]; exact g_four_hundred_eighty_six_le.trans (by decide)
  apply hcounts k
  rw [← pointwise_nine_seventeen_orders_eq]
  exact Finset.mem_sdiff.mpr ⟨hk, by simp [h270, h306, h350, h380, h448, h486]⟩

/--
info: 'Erdos1160.pointwise_le_nine_of_seventeen_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_seventeen_counts

end Erdos1160
