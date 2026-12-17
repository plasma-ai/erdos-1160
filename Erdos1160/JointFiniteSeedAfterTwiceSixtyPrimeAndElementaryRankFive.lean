module

public import Erdos1160.JointFiniteSeedAfterSmallSylowImageAndElementaryRankFive
public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders

/-!
# The exponent-twelve comparison after the two exceptional Sylow actions
-/

public section

open Finset

namespace Erdos1160

/-- The remaining 36 orders and the weighted non-elementary order-1024
residual suffice for the cumulative comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_abelian_rankFive
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 5757503985832644296) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_small_sylow_image_orders_and_nonElementary_abelian_rankFive
    (finiteSeedTwelve_sum_le_of_twice_sixty_prime_orders h12) h1024

end Erdos1160
