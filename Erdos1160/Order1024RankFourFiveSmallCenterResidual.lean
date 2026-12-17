module

public import Erdos1160.Order1024RankFourSixteenTwoTwoCount
public import Erdos1160.Order1024RankFiveNonabelianSmallCenter

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Deducting the rank-five nonabelian small-center branch

The remaining order-1024 count omits the counted small-center kernels.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The rank-four and rank-five residual after the nonabelian small-center count. -/
def Order1024RankFourFiveSmallCenterResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveSixteenTwoTwoResidual P ∧
    ¬ RankFiveNonabelianSmallCenterFrattini P

/-- The smaller residual allowance suffices for the existing mixed Frattini residual. -/
theorem order1024_sixteenTwoTwo_residual_le_of_small_center_residual
    (hrest : gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822) :
    gWith Order1024RankFourFiveSixteenTwoTwoResidual 1024 ≤ 18450637292230582 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveNonabelianSmallCenterFrattini, Order1024RankFourFiveSmallCenterResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := Order1024RankFourFiveSixteenTwoTwoResidual) (by
      intro P _ hp
      by_cases hP : RankFiveNonabelianSmallCenterFrattini P
      · exact ⟨0, hP⟩
      · exact ⟨1, hp, hP⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rank_five_nonabelian_small_center_frattini_le
    hrest).trans_eq (by decide +kernel))

end Erdos1160

/--
info: 'Erdos1160.order1024_sixteenTwoTwo_residual_le_of_small_center_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_sixteenTwoTwo_residual_le_of_small_center_residual
