module

public import Erdos1160.OrderFiveHundredTwentyEightNormalElevenSharp
public import Erdos1160.OrderFiveHundredTwentyEightSylow

/-!
# A sharper count of groups of order 528
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 756 isomorphism classes of groups of order 528. -/
theorem g_five_hundred_twenty_eight_le_756 : g 528 ≤ 756 :=
  g_five_hundred_twenty_eight_le_seven_hundred_fifty_six_of_normal_eleven
    has_normal_eleven_of_card_five_hundred_twenty_eight

end Erdos1160

/--
info: 'Erdos1160.g_five_hundred_twenty_eight_le_756' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_twenty_eight_le_756
