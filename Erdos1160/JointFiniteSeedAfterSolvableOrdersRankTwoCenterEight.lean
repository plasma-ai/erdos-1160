module

public import Erdos1160.JointFiniteSeedAfterSolvableOrders
public import Erdos1160.Order1024RankFourFiveRankTwoCenterEightResidual

/-!
# The exponent-twelve seed with the rank-two center-eight deduction

The 63-order subtotal combines with the narrower order-1024 residual.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

/-- The remaining upper-half subtotal and the narrower order-1024 residual
suffice for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_solvable_orders_and_rankTwoCenterEight_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSolvableOrders, g n ≤ 206578855639330634353)
    (h1024 : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 14607018445690806) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_solvable_orders_and_small_center_residual h12
    (order1024_smallCenter_residual_le_of_rankTwoCenterEight_residual h1024)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_solvable_orders_and_rankTwoCenterEight_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_solvable_orders_and_rankTwoCenterEight_residual
