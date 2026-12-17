module

public import Erdos1160.JointFiniteSeedAfterRankFivePivot
public import Erdos1160.JointFiniteSeedAfterSmallSylowImageOrders

/-!
# The exponent-twelve comparison after the small Sylow image counts
-/

public section

open Finset

namespace Erdos1160

/-- The remaining 38 upper-half orders and the weighted order-1024
residual suffice for the cumulative comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_small_sylow_image_orders_and_after_rankFive_pivot
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSmallSylowImageOrders, g n ≤ 206578847810818499511)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AfterRankFivePivot 1024 ≤ 5798748866013777608) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_pivot
    (finiteSeedTwelve_sum_le_of_small_sylow_image_orders h12) h1024

end Erdos1160
