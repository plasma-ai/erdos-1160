module

public import Erdos1160.FourFourTwoEchelonBudget
public import Erdos1160.RankFiveEightTwoTwoResidual

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Remove the two counted mixed abelian Frattini kernels
-/

public section

open Finset

namespace Erdos1160

/-- The remaining non-elementary abelian rank-five classes after both
verified mixed-kernel estimates. -/
def Order1024RankFiveUncountedAbelianKernels (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFiveAfterEightTwoTwo P ∧ ¬ RankFiveFourFourTwoKernel P

/-- A count of the remaining kernels completes the non-elementary abelian
rank-five input. -/
theorem gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_uncountedAbelianKernels
    (h : gWith Order1024RankFiveUncountedAbelianKernels 1024 ≤ 101816506097866629) :
    gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141 := by
  apply gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_afterEightTwoTwo
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveFourFourTwoKernel, Order1024RankFiveUncountedAbelianKernels]
  have hsplit : gWith Order1024RankFiveAfterEightTwoTwo 1024 ≤
      gWith RankFiveFourFourTwoKernel 1024 +
        gWith Order1024RankFiveUncountedAbelianKernels 1024 := by
    have hcover := Higman.gWith_le_sum_of_order_cover F
      (P := Order1024RankFiveAfterEightTwoTwo) (n := 1024) (by
        intro P _ hP
        by_cases he : RankFiveFourFourTwoKernel P
        · exact ⟨0, he⟩
        · exact ⟨1, hP, he⟩)
    simpa [F, Fin.sum_univ_two] using hcover
  exact hsplit.trans (Nat.add_le_add gWith_rankFiveFourFourTwoKernel_le h)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_uncountedAbelianKernels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_uncountedAbelianKernels
