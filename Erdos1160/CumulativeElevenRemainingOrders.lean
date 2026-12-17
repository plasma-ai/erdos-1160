module

public import Erdos1160.CumulativeElevenOrders1344And1920

import Erdos1160.Order1092Count
import Erdos1160.OrderOneThousandFiveHundredSixtyEight
import Erdos1160.OrderOneThousandFourHundredFiftySixCount
import Erdos1160.OrderOneThousandOneHundredTwenty
import Erdos1160.OrderTwoThousandCount

/-!
# The remaining count at exponent eleven

The verified counts at orders 1092, 1120, 1456, 1568, and 2000 reduce the
remaining upper-half subtotal.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The orders still needed in the upper-half comparison at exponent eleven. -/
def cumulativeElevenRemainingOrders : Finset ℕ :=
  cumulativeElevenOutstandingWithoutFourMixedOrders \ {1092, 1120, 1456, 1568, 2000}

/-- The upper-half comparison at exponent eleven follows from the remaining count. -/
theorem cumulative_eleven_other_upper_le_of_remaining_counts
    (h : ∑ n ∈ cumulativeElevenRemainingOrders, g n ≤ 385332338738536) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  let A : Finset ℕ := {1092, 1120, 1456, 1568, 2000}
  have hcap : (∑ n ∈ A, g n) ≤ 19267485634 := by
    unfold A
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    exact Nat.add_le_add order1092_le
      (Nat.add_le_add g_one_thousand_one_hundred_twenty_le
        (Nat.add_le_add g_one_thousand_four_hundred_fifty_six_le
          (Nat.add_le_add g_one_thousand_five_hundred_sixty_eight_le g_two_thousand_le)))
  exact cumulative_eleven_other_upper_le_without_four_mixed_orders
    (sum_g_le_add_of_sdiff (s := cumulativeElevenOutstandingWithoutFourMixedOrders) (t := A)
      h hcap)

end Erdos1160

/--
info: 'Erdos1160.cumulative_eleven_other_upper_le_of_remaining_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_other_upper_le_of_remaining_counts
