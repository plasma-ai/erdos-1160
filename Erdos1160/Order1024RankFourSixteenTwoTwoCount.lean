module

public import Erdos1160.SixteenTwoTwoFirstReferenceCount
public import Erdos1160.SixteenTwoTwoSecondReferenceCount
public import Erdos1160.SixteenTwoTwoThirdReferenceCount

/-!
# All three marked references at order 1024

The three explicit action censuses give the complete contribution of the
rank-four cyclic-sixteen mixed Frattini class.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The three marked reference counts close the mixed Frattini contribution. -/
theorem order1024_rank_four_sixteenTwoTwo_noncentral_frattini_le :
    gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ 60215441489920 :=
  rank_four_sixteenTwoTwo_classes_le_of_first_two_reference_counts
    sixteenTwoTwo_first_reference_classes_le sixteenTwoTwo_second_reference_classes_le

/-- The narrowed residual suffices for the old order-1024 allowance. -/
theorem order1024_mixed_thirty_two_residual_le_of_counted_sixteenTwoTwo
    (hrest : gWith Order1024RankFourFiveSixteenTwoTwoResidual 1024 ≤ 18450637292230582) :
    gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502 :=
  order1024_mixed_thirty_two_residual_le_of_sixteenTwoTwo_residual
    order1024_rank_four_sixteenTwoTwo_noncentral_frattini_le hrest

end Erdos1160

/--
info: 'Erdos1160.order1024_rank_four_sixteenTwoTwo_noncentral_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_four_sixteenTwoTwo_noncentral_frattini_le
