module

public import Erdos1160.Order1024RankBudget
public import Erdos1160.Order1024RankFiveCyclicFrattini
public import Erdos1160.Order1024RankSixCyclicFrattini
public import Erdos1160.Order1024RankSixElementaryFrattini
public import Erdos1160.Order1024RankSixMixedAbelianFrattini
public import Erdos1160.Order1024RankSixNonabelianFrattini
public import Erdos1160.Order1536SpecificRankComparison
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderSixteenAbelianModels
import Mathlib.Data.Fin.VecNotation

/-!
# Rank-six noncentral Frattini groups of order 1024

The Frattini subgroup has order sixteen. Its nonabelian, elementary,
cyclic and mixed abelian models give the four counting cases.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The combined bound for the noncentral Frattini groups of rank six. -/
theorem order1024_rank_six_noncentral_frattini_le :
    gWith (NoncentralFrattiniRank 6) 1024 ≤ 10691138918809600 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![RankSixNonabelianFrattini,
    RankSixElementaryNoncentralFrattini, RankSixCyclicSixteenNoncentralFrattini,
    RankSixMixedAbelianNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := NoncentralFrattiniRank 6) (by
    rintro P hP ⟨hr, hn⟩
    by_cases hab : IsMulCommutative (frattini P)
    · have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
      have hΦ : Nat.card (frattini P) = 16 := by
        have hidx := (frattini P).card_mul_index
        rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at hidx
        omega
      rcases order_sixteen_abelian_models (frattini P) hΦ hab.is_comm.comm with hc | h82 | h44 | h422 | he
      · exact ⟨2, hr, hc, hn⟩
      · exact ⟨3, hr, hn, Or.inl h82⟩
      · exact ⟨3, hr, hn, Or.inr (Or.inl h44)⟩
      · exact ⟨3, hr, hn, Or.inr (Or.inr h422)⟩
      · exact ⟨1, hr, he, hn⟩
    · exact ⟨0, hr, hab⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rank_six_nonabelian_frattini_classes_le
    (Nat.add_le_add order1024_rank_six_elementary_noncentral_frattini_classes_le
      (Nat.add_le_add order1024_rank_six_cyclic_noncentral_frattini_le
        order1024_rank_six_mixed_abelian_noncentral_frattini_le))).trans_eq (by decide +kernel))

/-- The remaining rank-four and rank-five classes at order 1024. -/
def Order1024RankFourFiveResidual (P : FiniteGrp.{0}) : Prop :=
  (Group.rank P = 4 ∨ Group.rank P = 5) ∧ ¬ frattini P ≤ center P ∧
    ¬ RankFiveCyclicThirtyTwoNoncentralFrattini P

/-- A bound on the remaining two ranks suffices for the order-1024 bound. -/
theorem order1024_le_two_pow56_of_rank_four_five_frattini_residual
    (hRest : gWith Order1024RankFourFiveResidual 1024 ≤ 18591709788034998) : g 1024 ≤ 2 ^ 56 := by
  apply order1024_le_two_pow56_of_middle_ranks
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![RankFiveCyclicThirtyTwoNoncentralFrattini,
    NoncentralFrattiniRank 6, Order1024RankFourFiveResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := fun P => (4 ≤ Group.rank P ∧ Group.rank P ≤ 6) ∧ ¬ frattini P ≤ center P) (by
      rintro P _ ⟨⟨hr₄, hr₆⟩, hn⟩
      by_cases hC : RankFiveCyclicThirtyTwoNoncentralFrattini P
      · exact ⟨0, hC⟩
      by_cases hr : Group.rank P = 6
      · exact ⟨1, hr, hn⟩
      exact ⟨2, (show Group.rank P = 4 ∨ Group.rank P = 5 by omega), hn, hC⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rank_five_cyclic_noncentral_frattini_le
    (Nat.add_le_add order1024_rank_six_noncentral_frattini_le hRest)).trans_eq (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_noncentral_frattini_le

/-- info: 'Erdos1160.order1024_le_two_pow56_of_rank_four_five_frattini_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_le_two_pow56_of_rank_four_five_frattini_residual
