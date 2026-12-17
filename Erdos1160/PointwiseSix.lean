module

public import Erdos1160.OrderFortyEight
public import Erdos1160.OrderFortyEightNormalThree
public import Erdos1160.OrderFortyEightNormalTwo
public import Erdos1160.OrderSixtyFourLower
public import Erdos1160.OrderThirtyTwoLower
public import Erdos1160.PointwiseSixMixedOrders

/-!
# The pointwise comparison through exponent six

Doubling fifty-one order-thirty-two group classes and adding thirteen
classes outside the doubled image gives sixty-four distinct group classes.
-/

@[expose] public section

namespace Erdos1160

/-- At least sixty-four isomorphism classes of groups have order sixty-four. -/
theorem sixty_four_le_g_sixty_four : 64 ≤ g 64 := by
  have h32 := fifty_one_le_g_thirty_two
  have h64 := g_thirty_two_add_thirteen_le_g_sixty_four
  omega

/-- At most sixty-three isomorphism classes of groups have order forty-eight. -/
theorem g_forty_eight_le_sixty_three : g 48 ≤ 63 := by
  have hthree := normal_three_forty_eight_classes_le
  have htwo := normal_sylow_two_nonnormal_three_forty_eight_classes_le g_sixteen_le_fourteen
  have h := g_forty_eight_le_split_counts
  omega

/-- The pointwise comparison holds for `m ≤ 6` without an assumed table of group counts. -/
theorem pointwise_le_six {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 6) :
    g n ≤ g (2 ^ m) :=
  pointwise_le_six_of_forty_eight ((by decide : 50 ≤ 64).trans sixty_four_le_g_sixty_four)
    (g_forty_eight_le_sixty_three.trans ((by decide : 63 ≤ 64).trans sixty_four_le_g_sixty_four)) hn hnm hm

/-- info: 'Erdos1160.sixty_four_le_g_sixty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixty_four_le_g_sixty_four

/-- info: 'Erdos1160.g_forty_eight_le_sixty_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_forty_eight_le_sixty_three

/-- info: 'Erdos1160.pointwise_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_six

end Erdos1160
