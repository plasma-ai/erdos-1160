module

public import Erdos1160.JointFiniteSeedAfterSylowKernelWeighted3072
public import Erdos1160.Order1024RankFivePivotCount

/-!
# The 43-order and large-center residuals after removing the rank-five pivot
-/

public section

open Finset

namespace Erdos1160

theorem order1024_weighted_large_center_le_after_rankFive_pivot
    (h : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AfterRankFivePivot 1024 ≤ 5798748866013777608) :
    20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 5823093290403319496 := by
  have hc := order1024_rankFive_abelian_le_after_pivot
  omega

theorem finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_pivot
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AfterRankFivePivot 1024 ≤ 5798748866013777608) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_sylow_kernel_orders_and_weighted_residual h12
    (order1024_weighted_large_center_le_after_rankFive_pivot h1024)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_pivot
