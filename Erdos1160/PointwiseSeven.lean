module

public import Erdos1160.PointwiseSevenArithmetic

import Erdos1160.OrderEighty
import Erdos1160.OrderEightyOne
import Erdos1160.OrderHundred
import Erdos1160.OrderNinety
import Erdos1160.OrderNinetySixComparison
import Erdos1160.OrderOneHundredEight
import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderSeventyFive
import Erdos1160.OrderSeventyTwo
import Erdos1160.PrimeCubeCount

/-!
# The pointwise comparison through exponent seven

The separate counts for the exceptional orders complete the finite range
through order 128.
-/

@[expose] public section

namespace Erdos1160

/-- If `0 < n ≤ 2^m` and `m ≤ 7`, then `g n ≤ g (2^m)`. -/
theorem pointwise_le_seven {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 7) :
    g n ≤ g (2 ^ m) := by
  apply pointwise_le_seven_of_exceptional_counts _ hn hnm hm
  intro k hk
  simp only [pointwiseSevenExceptionalOrders, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact g_seventy_two_le_two_hundred_ninety_one.trans (by decide)
  · rw [h]; exact g_seventy_five_le_four_hundred_eighty_one.trans (by decide)
  · rw [h]; exact g_eighty_le_two_hundred_fifty_two.trans (by decide)
  · rw [h]; exact g_eighty_one_le_542
  · rw [h]; exact g_ninety_le_ninety.trans (by decide)
  · rw [h]; exact g_ninety_six_le_five_hundred_thirty_nine.trans (by decide)
  · rw [h]; exact g_hundred_le_three_hundred.trans (by decide)
  · rw [h]; exact g_one_hundred_five_le_fifteen.trans (by decide)
  · rw [h]; exact g_one_hundred_eight_le_542
  · rw [h]; exact g_one_hundred_twelve_le_two_hundred_fifty_two.trans (by decide)
  · rw [h]; exact g_one_hundred_twenty_le_two_hundred_ninety_seven.trans (by decide)
  · rw [h]; exact g_one_hundred_twenty_five_le.trans (by decide)

/-- info: 'Erdos1160.pointwise_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_seven

end Erdos1160
