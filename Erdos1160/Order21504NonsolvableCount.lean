module

public import Erdos1160.OddTwentyOneMarkedCount
public import Erdos1160.Order10752NonsolvableCount

import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderSixtyFourRankTwoDeduplicated

/-! # Nonsolvable groups of order 21504 -/

@[expose] public section

namespace Erdos1160

/-- The binary core has order 128 or 64. The corresponding quotients have orders 168 and 336. -/
theorem gWith_order21504_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 21504 ≤ 716558764273349600854981879681232854780477440 :=
  (TwentyOne.nonsolvable_le (by decide : 4 ≤ 10)
    g_one_hundred_twenty_eight_le_73365 g_sixty_four_le_267).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order21504_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order21504_nonsolvable_le
