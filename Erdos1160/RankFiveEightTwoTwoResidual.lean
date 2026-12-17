module

public import Erdos1160.Order1024RankFiveEightTwoTwoFrattini
public import Erdos1160.Order1024RankFiveElementaryThirtyTwo

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Remove the cyclic-eight times elementary-four Frattini kernel
-/

public section

open Finset

namespace Erdos1160

/-- The non-elementary abelian rank-five classes outside the counted
cyclic-eight times elementary-four Frattini family. -/
def Order1024RankFiveAfterEightTwoTwo (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFiveNonElementaryAbelianResidual P ∧ ¬ RankFiveEightTwoTwoNoncentralFrattini P

/-- Count the verified cyclic-eight kernel family and the other
non-elementary abelian rank-five classes separately. -/
theorem gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_afterEightTwoTwo
    (h : gWith Order1024RankFiveAfterEightTwoTwo 1024 ≤ 126167587686717317) :
    gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveEightTwoTwoNoncentralFrattini, Order1024RankFiveAfterEightTwoTwo]
  have hsplit : gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤
      gWith RankFiveEightTwoTwoNoncentralFrattini 1024 +
        gWith Order1024RankFiveAfterEightTwoTwo 1024 := by
    have hcover := Higman.gWith_le_sum_of_order_cover F
      (P := Order1024RankFiveNonElementaryAbelianResidual) (n := 1024) (by
        intro P _ hP
        by_cases he : RankFiveEightTwoTwoNoncentralFrattini P
        · exact ⟨0, he⟩
        · exact ⟨1, hP, he⟩)
    simpa [F, Fin.sum_univ_two] using hcover
  exact hsplit.trans (Nat.add_le_add order1024_rank_five_eight_two_two_noncentral_frattini_le h)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_afterEightTwoTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_afterEightTwoTwo
