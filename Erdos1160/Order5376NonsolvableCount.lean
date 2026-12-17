module

public import Erdos1160.OddTwentyOneMarkedCount

import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderFortyEightNormalThree

/-! # Nonsolvable groups of order 5376 -/

@[expose] public section

namespace Erdos1160

/-- The binary core has order 32 or 16. The corresponding quotients have orders 168 and 336. -/
theorem gWith_order5376_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 5376 ≤ 9325936474336556199444480 :=
  (TwentyOne.nonsolvable_le (by decide : 4 ≤ 8)
    g_thirty_two_le_fifty_one g_sixteen_le_fourteen).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order5376_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order5376_nonsolvable_le
