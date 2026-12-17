module

public import Erdos1160.Order3072AbelianRankFiveResidual
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The rank-five abelian allowance after the rank-four child count
-/

public section

open Finset

namespace Erdos1160

/-- The all-rank-four bound covers the exact rank-four residual at its original weight. -/
theorem order1024_abelian_weighted_residual_of_rank_four_bound
    (h₄ : gWith (fun P : FiniteGrp.{0} => Group.rank P = 4) 1024 ≤ 71603384066506752)
    (h₅ : gWith Order1024AbelianRankFiveResidual 1024 ≤ 128127992635070341) :
    20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 6044675416192667336 := by
  have h : gWith (Order1024UncountedRank 4) 1024 ≤ 71603384066506752 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans h₄
  omega

end Erdos1160
