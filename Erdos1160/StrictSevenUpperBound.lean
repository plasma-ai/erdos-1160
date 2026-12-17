module

public import Erdos1160.StrictSevenExtraOrders

import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderEightyTight
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderTwentyFourTight

/-!
# The exponent-seven cumulative upper bound

The revised ordinary subtotal and ten finite model counts leave a single
lower bound on the difference between the counts at orders 128 and 64.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The strict prefix below order 128, with order 64 omitted, is at most 1413. -/
theorem cumulative_seven_without_predecessor_le_1413 : cumulativeWithoutPredecessor 7 ≤ 1413 := by
  have h := cumulative_seven_without_predecessor_le_747_add
  have h24 := g_twenty_four_le_eighteen
  have h32 := g_thirty_two_le_fifty_one
  have h56 := g_fifty_six_le_thirteen
  have h72 := g_seventy_two_le_fifty
  have h80 := g_eighty_le_fifty_two
  have h88 := g_eighty_eight_le_twelve
  have h96 := g_ninety_six_le_three_hundred_nine
  have h104 := g_one_hundred_four_le_fourteen
  have h108 := g_one_hundred_eight_le_99
  have h120 := g_one_hundred_twenty_le_forty_eight
  simp [cumulativeSevenUnbudgetedOrders, cumulativeSevenExtraOrders, sum_insert] at h
  omega

/-- A gap of at least 1414 gives the strict exponent-seven comparison. -/
theorem cumulative_seven_of_gap_lower (hgap : 1414 ≤ g 128 - g 64) :
    ∑ n ∈ Ico 1 (2 ^ 7), g n < g (2 ^ 7) :=
  cumulative_lt_of_without_predecessor_lt (by decide)
    (cumulative_seven_without_predecessor_le_1413.trans_lt (Nat.lt_of_succ_le hgap))

end Erdos1160

/-- info: 'Erdos1160.cumulative_seven_of_gap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_seven_of_gap_lower
