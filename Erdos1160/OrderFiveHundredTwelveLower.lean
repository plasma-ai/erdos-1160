module

public import Erdos1160.HigmanCount

/-!
# A lower bound for groups of order 512

Higman's count with five generators and four central coordinates gives
the comparison budget for exponent nine.
-/

@[expose] public section

namespace Erdos1160.Higman

/-- There are at least 5,716,431 isomorphism classes of groups of order 512. -/
theorem g_five_hundred_twelve_lower :
    5716431 ≤ g 512 := by
  have h := higman_count_exact 5 4
  rw [show glCard 5 = 9999360 by decide +kernel,
    show glCard 4 = 20160 by decide +kernel] at h
  norm_num at h
  omega

/--
info: 'Erdos1160.Higman.g_five_hundred_twelve_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_five_hundred_twelve_lower

end Erdos1160.Higman
