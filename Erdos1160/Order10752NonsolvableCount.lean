module

public import Erdos1160.OddTwentyOneMarkedCount

import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThirtyTwoRootMerge

/-! # Nonsolvable groups of order 10752 -/

@[expose] public section

namespace Erdos1160

/-- The binary core has order 64 or 32. The corresponding quotients have orders 168 and 336. -/
theorem gWith_order10752_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 10752 ≤ 20274518966691602555010401414676480 :=
  (TwentyOne.nonsolvable_le (by decide : 4 ≤ 9)
    g_sixty_four_le_267 g_thirty_two_le_fifty_one).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order10752_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order10752_nonsolvable_le
