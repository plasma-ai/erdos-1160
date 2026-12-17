module

public import Erdos1160.JointFiniteSeedAfter3968
public import Erdos1160.Order1024RankFiveRankTwoCenterEightCount

/-!
# Order 1024 after the rank-two center-eight branch

The residual also omits rank-five groups with a rank-two Frattini subgroup
and center of order eight.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

/-- The order-1024 classes outside the small-center and rank-two center-eight branches. -/
def Order1024RankFourFiveRankTwoCenterEightResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveSmallCenterResidual P ∧ ¬ RankFiveRankTwoCenterEightFrattini P

/-- The rank-two center-eight family and its complement suffice for the prior cap. -/
theorem order1024_smallCenter_residual_le_of_rankTwoCenterEight_residual
    (hrest : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 14607018445690806) :
    gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822 :=
  order1024_le_of_rankTwoCenterEight_residual Order1024RankFourFiveSmallCenterResidual hrest

/-- The narrower order-1024 premise suffices in the current exponent-twelve seed. -/
theorem finiteCumulative_thirteen_of_orders2688_3200_3968_and_rankTwoCenterEight_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3968Orders, g n ≤ 209206709638246627655)
    (h1024 : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 14607018445690806) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_orders2688_3200_3968_and_small_center_residual h12
    (order1024_smallCenter_residual_le_of_rankTwoCenterEight_residual h1024)

end Erdos1160

/--
info: 'Erdos1160.order1024_smallCenter_residual_le_of_rankTwoCenterEight_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_smallCenter_residual_le_of_rankTwoCenterEight_residual

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_orders2688_3200_3968_and_rankTwoCenterEight_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_orders2688_3200_3968_and_rankTwoCenterEight_residual
