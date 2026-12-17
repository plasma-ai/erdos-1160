module

public import Erdos1160.Order1024RankFiveAbelianKernelRemainder
public import Erdos1160.Order1024RankFiveEightFourFrattini
public import Erdos1160.OrderThirtyTwoAbelianModels

import all Erdos1160.FourFourTwoResidualCover
import all Erdos1160.Order1024RankFiveAbelianKernelRemainder
import all Erdos1160.Order1024RankFiveRankTwoCenterEight
import all Erdos1160.RankFiveEightTwoTwoResidual
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases

/-!
# The remaining abelian Frattini kernels at rank five
-/

public section

open Finset Subgroup

namespace Erdos1160

/-- The rank-five groups with a noncentral Frattini subgroup isomorphic
to a prescribed abelian model of order thirty-two. -/
def RankFiveNoncentralAbelianKernelModel (i : Fin 7) (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* OrderThirtyTwoAbelianModel i) ∧ ¬ frattini P ≤ center P

/-- The classes still to count have Frattini subgroup cyclic-eight times
cyclic-four or cyclic-four times elementary-eight. -/
theorem order1024_rank_five_uncounted_abelian_kernel_cover {P : FiniteGrp.{0}}
    (hP : Nat.card P = 1024) (h : Order1024RankFiveUncountedAbelianKernels P) :
    RankFiveNoncentralAbelianKernelModel 2 P ∨ RankFiveNoncentralAbelianKernelModel 5 P := by
  have hnonElementary := h.1.1
  have hRank := hnonElementary.1.1
  have hr := hRank.2
  have hsmall : Order1024RankFourFiveSmallCenterResidual P := hRank.1.1
  have hmixed : Order1024RankFourFiveMixedThirtyTwoResidual P := hsmall.1.1
  have hn := hmixed.1.2.1
  have hc := isMulCommutative_iff.mp hnonElementary.1.2
  obtain ⟨i, ⟨e⟩⟩ := order_thirty_two_abelian_model_cover (frattini P)
    (rankFive_frattini_order P hP hr) hc
  fin_cases i
  · exact (hmixed.1.2.2 ⟨hr, ⟨e⟩, hn⟩).elim
  · exact (hmixed.2 ⟨hr, ⟨e⟩, hn⟩).elim
  · exact Or.inl ⟨hr, ⟨e⟩, hn⟩
  · exact (h.1.2 ⟨hr, ⟨e⟩, hn⟩).elim
  · exact (h.2 ⟨hr, ⟨e⟩⟩).elim
  · exact Or.inr ⟨hr, ⟨e⟩, hn⟩
  · apply (hnonElementary.2 ?_).elim
    intro x
    let v : frattini P ≃* Multiplicative (Fin 5 → ZMod 2) := e
    apply v.injective
    rw [map_pow, map_one]
    exact (show ∀ z : Multiplicative (Fin 5 → ZMod 2), z ^ 2 = 1 by decide +kernel) (v x)

/-- Add counts of the two remaining model types to the counted order-1024
non-elementary abelian rank-five classes. -/
theorem gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_eightFour_and_fourTwoThree
    {eightFour fourTwoThree : ℕ}
    (h8 : gWith (RankFiveNoncentralAbelianKernelModel 2) 1024 ≤ eightFour)
    (h4 : gWith (RankFiveNoncentralAbelianKernelModel 5) 1024 ≤ fourTwoThree)
    (hbudget : eightFour + fourTwoThree ≤ 101816506097866629) :
    gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141 := by
  apply gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_uncountedAbelianKernels
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveNoncentralAbelianKernelModel 2, RankFiveNoncentralAbelianKernelModel 5]
  have hsplit : gWith Order1024RankFiveUncountedAbelianKernels 1024 ≤
      gWith (RankFiveNoncentralAbelianKernelModel 2) 1024 +
        gWith (RankFiveNoncentralAbelianKernelModel 5) 1024 := by
    have hcover := Higman.gWith_le_sum_of_order_cover F
      (P := Order1024RankFiveUncountedAbelianKernels) (n := 1024) (by
        intro P hP h
        rcases order1024_rank_five_uncounted_abelian_kernel_cover hP h with h8' | h4'
        · exact ⟨0, h8'⟩
        · exact ⟨1, h4'⟩)
    simpa [F, Fin.sum_univ_two] using hcover
  exact hsplit.trans ((Nat.add_le_add h8 h4).trans hbudget)

/-- The checked cyclic-eight times cyclic-four count leaves only the
cyclic-four times elementary-eight family. -/
theorem gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_fourTwoThree
    (h4 : gWith (RankFiveNoncentralAbelianKernelModel 5) 1024 ≤ 101792074658748293) :
    gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141 := by
  have hcover : gWith (RankFiveNoncentralAbelianKernelModel 2) 1024 ≤
      gWith RankFiveEightFourFrattini 1024 :=
    Higman.gWith_le_of_order_cover fun _ _ h => ⟨h.1, h.2.1⟩
  exact gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_eightFour_and_fourTwoThree
    (hcover.trans order1024_rank_five_eight_four_frattini_le) h4 (by decide)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_fourTwoThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_fourTwoThree
