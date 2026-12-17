module

public import Erdos1160.JointFiniteSeedAfterSmallSylowImageOrders
public import Erdos1160.Order1024RankFiveElementaryThirtyTwo

/-!
# The exponent-twelve comparison after the elementary rank-five kernels
-/

public section

open Finset

namespace Erdos1160

/-- The remaining 38 orders and the weighted non-elementary order-1024
residual suffice for the cumulative comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_small_sylow_image_orders_and_nonElementary_abelian_rankFive
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSmallSylowImageOrders, g n ≤ 206578847810818499511)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 5757503985832644296) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_sylow_kernel_orders_and_nonElementary_abelian_rankFive
    (finiteSeedTwelve_sum_le_of_small_sylow_image_orders h12) h1024

end Erdos1160
