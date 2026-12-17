module

public import Erdos1160.Order1024RankFourSmallCenter
public import Erdos1160.Order3072AbelianRankFiveResidual
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Counting the rank-four small centers in the weighted residual
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The old rank-four residual restricted to Frattini centers of order larger than four. -/
def Order1024RankFourLargeCenterResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024UncountedRank 4 P ∧ 4 < Nat.card (center (frattini P))

theorem order1024_abelian_weighted_residual_le_of_large_center
    (hremaining : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 5823093290403319496) :
    20 * gWith (Order1024UncountedRank 4) 1024 + 36 * gWith Order1024AbelianRankFiveResidual 1024 ≤
      6044675416192667336 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![RankFourSmallCenterFrattini, Order1024RankFourLargeCenterResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (P := Order1024UncountedRank 4) (n := 1024) (by
    intro P _ h
    by_cases hz : 4 < Nat.card (center (frattini P))
    · exact ⟨1, h, hz⟩
    · exact ⟨0, h.2, Nat.le_of_not_gt hz⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change gWith (Order1024UncountedRank 4) 1024 ≤ gWith RankFourSmallCenterFrattini 1024 +
    gWith Order1024RankFourLargeCenterResidual 1024 at h
  have hcap := order1024_rankFourSmallCenterFrattini_le
  omega

theorem order3072_le_two_pow67_of_rankFour_large_center_and_rankFive_abelian
    (h : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 5823093290403319496) :
    g 3072 ≤ 2 ^ 67 :=
  order3072_le_two_pow67_of_rankFive_abelian_residual (order1024_abelian_weighted_residual_le_of_large_center h)

theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFour_large_center_and_rankFive_abelian
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 5823093290403319496) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFive_abelian_residual h12
    (order1024_abelian_weighted_residual_le_of_large_center h1024)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFour_large_center_and_rankFive_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFour_large_center_and_rankFive_abelian
