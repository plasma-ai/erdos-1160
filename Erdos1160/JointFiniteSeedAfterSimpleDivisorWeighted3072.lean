module

public import Erdos1160.JointFiniteSeedAfterRankWeighted3072
public import Erdos1160.JointFiniteSeedAfterSimpleDivisorOrders

/-!
# The exponent-twelve comparison after the nine simple-divisor counts
-/

public section

open Finset

namespace Erdos1160

/-- The remaining 47 orders and the weighted rank-four and rank-five classes at order
1024 suffice for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_weighted_rank_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h1024 : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith (Order1024UncountedRank 5) 1024 ≤ 36040959558165941960) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_transfer_orders_and_weighted_rank_residual
    (finiteSeedTwelve_sum_le_of_simple_divisor_orders h12) h1024

/-- A single upper bound on the order-1024 residual can cover both ranks. -/
theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_wider_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h1024 : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 1001137765504609498) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_simple_divisor_orders_and_weighted_rank_residual h12
    (order1024_weighted_residual_le_of_count h1024)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_wider_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_wider_residual
