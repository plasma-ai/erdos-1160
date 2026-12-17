module

public import Erdos1160.FourFourRankFiveCyclicBudget
public import Erdos1160.FourFourRankFiveHigherFastBudgets
public import Erdos1160.FourTimesFourRankFiveActionCharts
public import Erdos1160.NormalSylowTwoKernelCount
import all Erdos1160.FourFourRankFiveHigherFastBudgets
import all Erdos1160.FourTimesFourRankFiveActionCharts
import all Erdos1160.FourTimesFourRankFiveChartCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Rank-five noncentral Frattini subgroups of type C4 × C4

The centralizer index separates the two cyclic marks from the higher-rank
action rows. The raw bound transfers to groups with a normal Sylow two
subgroup by the order-nine bound on Sylow three subgroups of its automorphism group.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

/-- Rank-five groups with a noncentral Frattini subgroup of type C4 × C4. -/
def RankFiveFourFourNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* FourTimesFourKernel) ∧ ¬ frattini P ≤ center P

private def RankFiveFourFourFrattiniHigherAction (P : FiniteGrp.{0}) : Prop :=
  RankFiveFourFourNoncentralFrattini P ∧ (centralizer (frattini P : Set P)).index ≠ 2

private theorem order512_rank_five_four_four_frattini_higher_action_le :
    gWith RankFiveFourFourFrattiniHigherAction 512 ≤ 305949310976 := by
  apply gWith_order512_four_four_higher_action_fast_cover_le
  rintro P hP ⟨⟨hr, hK, hn⟩, hi⟩
  obtain ⟨j, S, x, hcard, hker, hchart, hact⟩ :=
    rank_five_four_times_four_action_chart_cover P hP hr hK hn
  have hidx : (centralizer (frattini P : Set P)).index = 2 ^ fourFourActionRowRank j := by
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker] at hcard
    exact hcard
  have hj : 2 ≤ fourFourActionRowRank j := by
    have hpos := (fourFourActionRowRank_range j).1
    by_contra! h
    have he : fourFourActionRowRank j = 1 := by omega
    rw [he] at hidx
    exact hi hidx
  exact ⟨j, hj, S, x, hchart, hact⟩

/-- The raw count for rank-five noncentral C4 × C4 Frattini kernels at order 512. -/
theorem order512_rank_five_four_four_noncentral_frattini_le :
    gWith RankFiveFourFourNoncentralFrattini 512 ≤ 1406534680576 := by
  let F (i : Fin 2) := if i = 0 then RankFiveFourFourFrattiniIndexTwo
    else RankFiveFourFourFrattiniHigherAction
  have hsum := Higman.gWith_le_sum_of_order_cover F (P := RankFiveFourFourNoncentralFrattini)
    (n := 512) (fun P _ h => by
      by_cases hi : (centralizer (frattini P : Set P)).index = 2
      · exact ⟨0, h.1, h.2.1, hi⟩
      · exact ⟨1, h, hi⟩)
  refine hsum.trans ?_
  rw [Fin.sum_univ_two]
  have hc : gWith (F 0) 512 ≤ 1100585369600 := order512_rank_five_four_four_frattini_index_two_tight_le
  have hh : gWith (F 1) 512 ≤ 305949310976 := order512_rank_five_four_four_frattini_higher_action_le
  exact Nat.add_le_add hc hh

/-- The normal Sylow-two branch with a rank-five noncentral C4 × C4 Frattini kernel at order 1536. -/
theorem normal_sylow_two_order1536_rank_five_four_four_noncentral_frattini_le :
    gWith (HasNormalSylowTwoKernel RankFiveFourFourNoncentralFrattini) 1536 ≤ 7032673402880 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankFiveFourFourNoncentralFrattini
    9 5 (fun P hP hr => by
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_dvd_gl_three_part (IsPGroup.of_card hP) S
      have hpart : (3 : ℕ) ^ (Higman.glCard 5).factorization 3 = 9 := by
        rw [Higman.factorization_glCard_three]
        decide +kernel
      rw [hr.1, hpart] at hS
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_of_dvd (by decide) hS) 1)).trans_eq
        (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_five_four_four_noncentral_frattini_le)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_four_four_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_four_four_noncentral_frattini_le

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_five_four_four_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_five_four_four_noncentral_frattini_le
