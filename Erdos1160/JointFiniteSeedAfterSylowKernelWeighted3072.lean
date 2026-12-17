module

public import Erdos1160.JointFiniteSeedAfterSylowKernelOrders
public import Erdos1160.Order3072RankFourLargeCenterResidual

/-!
# The exponent-twelve comparison after the Sylow action and center counts
-/

public section

open Finset

namespace Erdos1160

/-- The remaining 43 orders and the weighted large-center and abelian
order-1024 counts give the cumulative comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_sylow_kernel_orders_and_weighted_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 5823093290403319496) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFour_large_center_and_rankFive_abelian
    (finiteSeedTwelve_sum_le_of_sylow_kernel_orders h12) h1024

end Erdos1160
