module

public import Erdos1160.HigmanCount

/-!
# A lower bound for groups of order 256

Higman's count with five generators and three central coordinates gives
the comparison budget for the next finite range.
-/

@[expose] public section

namespace Erdos1160.Higman

/-- There are at least 20,940 isomorphism classes of groups of order 256. -/
theorem twenty_thousand_nine_hundred_forty_le_g_two_fifty_six : 20940 ≤ g 256 := by
  have h := higman_count_exact 5 3
  rw [show glCard 5 = 9999360 by decide +kernel,
    show glCard 3 = 168 by decide +kernel] at h
  norm_num at h
  omega

/--
info: 'Erdos1160.Higman.twenty_thousand_nine_hundred_forty_le_g_two_fifty_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twenty_thousand_nine_hundred_forty_le_g_two_fifty_six

end Erdos1160.Higman
