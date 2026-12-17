module

public import Erdos1160.CumulativeNineGroupCounts
import Erdos1160.OrderFiveHundredTwelveDisjointLower

/-!
# The strict cumulative comparison at exponent nine
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The group count at order 512 exceeds the sum of the counts at all smaller positive orders. -/
theorem cumulative_nine_lt_proved : ∑ n ∈ Ico 1 (2 ^ 9), g n < g (2 ^ 9) := by
  have hcount := cumulative_nine_without_predecessor_le_8232168
  have hgap := Higman.g_five_hundred_twelve_disjoint_gap_le
  apply cumulative_lt_of_without_predecessor_lt (by decide)
  change cumulativeWithoutPredecessor 9 < g 512 - g 256
  omega

end Erdos1160

/--
info: 'Erdos1160.cumulative_nine_lt_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_nine_lt_proved
