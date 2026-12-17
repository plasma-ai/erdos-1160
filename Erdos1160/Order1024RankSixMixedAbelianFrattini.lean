module

public import Erdos1160.Order1024RankSixEightTwoFrattini
public import Erdos1160.Order1024RankSixFourFourFrattini
public import Erdos1160.Order1024RankSixFourTwoTwoFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Rank-six groups with mixed abelian noncentral Frattini subgroup
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- Rank six with a noncentral Frattini subgroup of one of the three mixed abelian types of order sixteen. -/
def RankSixMixedAbelianNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ ¬ frattini P ≤ center P ∧
    (Nonempty (frattini P ≃* MixedAbelianKernelSixteen) ∨
      Nonempty (frattini P ≃* FourTimesFourKernel) ∨
      Nonempty (frattini P ≃* InversionMixedKernelSixteen))

/-- The sum of the three mixed abelian order-sixteen Frattini counts. -/
theorem order1024_rank_six_mixed_abelian_noncentral_frattini_le :
    gWith RankSixMixedAbelianNoncentralFrattini 1024 ≤ 10110594606694400 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![RankSixEightTwoNoncentralFrattini,
    RankSixFourFourNoncentralFrattini, RankSixFourTwoTwoNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixMixedAbelianNoncentralFrattini) (n := 1024)
    (fun P _ h => by
      obtain ⟨hr, hn, h | h | h⟩ := h
      · exact ⟨0, hr, h, hn⟩
      · exact ⟨1, hr, h, hn⟩
      · exact ⟨2, hr, h, hn⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_three]
  exact (Nat.add_le_add (Nat.add_le_add order1024_rank_six_eight_two_noncentral_frattini_classes_le
    order1024_rank_six_four_four_noncentral_frattini_le)
    order1024_rank_six_four_two_two_noncentral_frattini_le).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_mixed_abelian_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_mixed_abelian_noncentral_frattini_le
