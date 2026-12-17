module

public import Erdos1160.Order1536BoundLowRanks
public import Erdos1160.Order512RankFourCount
public import Erdos1160.Order512RankFiveFourTwoTwoFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- The order-1536 term satisfies the finite cumulative allowance at
exponent eleven. -/
theorem order1536_le_two_pow49 : g 1536 ≤ 2 ^ 49 := by
  have h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ 2 ^ 43 := by
    refine le_trans (Higman.gWith_le_of_order_cover ?_) (order512_rank_four_le.trans (by decide +kernel))
    intro P _ hP
    exact hP.1
  have hM : gWith (RankFiveNoncentralFrattiniModel
      (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512 ≤ 2 ^ 40 :=
    order512_rank_five_four_two_two_noncentral_frattini_le.trans (by decide +kernel)
  exact order1536_le_two_pow49_of_rank_four_and_five h₄
    (order512_rank_five_noncentral_frattini_le_of_mixed_four_two_two hM)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49
