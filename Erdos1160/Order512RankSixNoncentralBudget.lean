module

public import Erdos1160.Order1536RankSixAbelianBudget
public import Erdos1160.Order1536RankSixMixedAbelianTightening
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OrderEight

/-!
# Counting the rank-six kernels before the Sylow-three action

These bounds count the groups of order 512 themselves. They apply to both
the ordinary order-three action and the binary character on a complement.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private abbrev RankSixMixedNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
    ¬ frattini P ≤ center P

/-- The rank-six noncentral Frattini kernel count at order 512, before
counting the extensions by a group of order three. -/
theorem order512_rank_six_noncentral_frattini_classes_le :
    gWith RankSixNoncentralFrattini 512 ≤ 692097908736 := by
  let F : Fin 5 → FiniteGrp.{0} → Prop := ![RankSixNonabelianFrattini,
    RankSixCyclicFrattiniIndexTwo, RankSixElementaryFrattiniIndexTwo,
    RankSixElementaryFrattiniIndexFour, RankSixMixedNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := RankSixNoncentralFrattini) (by
    rintro P hP ⟨hr, hn⟩
    by_cases hab : IsMulCommutative (frattini P)
    · let : IsMulCommutative (frattini P) := hab
      have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
      have hΦ : Nat.card (frattini P) = 8 := by
        have hcard := (frattini P).card_mul_index
        rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at hcard
        omega
      rcases order_eight_abelian_models (frattini P) hΦ with hc | hm | he
      · exact ⟨1, rank_six_cyclic_frattini_noncentral_index_two P hP hr hc hn⟩
      · exact ⟨4, hr, hm, hn⟩
      · rcases rank_six_elementary_frattini_indices P hP hr he hn with h₂ | h₄
        · exact ⟨2, hr, he, h₂⟩
        · exact ⟨3, hr, he, h₄⟩
    · exact ⟨0, hr, hab⟩)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add order512_rank_six_nonabelian_frattini_classes_le
    (Nat.add_le_add order512_rank_six_cyclic_frattini_index_two_classes_le
      (Nat.add_le_add order512_rank_six_elementary_cyclic_classes_le
        (Nat.add_le_add order512_rank_six_elementary_index_four_classes_le
          order512_rank_six_mixed_abelian_noncentral_frattini_tight_le))))

end Erdos1160

/-- info: 'Erdos1160.order512_rank_six_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_six_noncentral_frattini_classes_le
