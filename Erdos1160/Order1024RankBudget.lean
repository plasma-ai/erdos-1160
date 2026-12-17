module

public import Erdos1160.CentralFrattiniRankCount
public import Erdos1160.Order1024LowRankCount
public import Erdos1160.Order1024RankEightNoncentralFrattini
public import Erdos1160.Order1024RankSevenCyclicFrattini
public import Erdos1160.Order1024RankSevenElementaryFrattini
public import Erdos1160.Order1024RankSevenMixedAbelian
public import Erdos1160.Order1024RankSevenNonabelianFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OrderEight
import all Erdos1160.OrderSixtyFourFrattiniInverters

/-!
# The order-1024 budget by generator rank

The outer ranks, the central Frattini groups and the small noncentral
Frattini models at high rank are counted by their respective covers.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem order1024_rank_seven_noncentral_classes_le :
    gWith (fun P => Group.rank P = 7 ∧ ¬ frattini P ≤ center P) 1024 ≤ 9024937738108928 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![RankSevenCyclicNoncentralFrattini,
    RankSevenMixedAbelianNoncentralFrattini,
    fun P => Group.rank P = 7 ∧ Nonempty (frattini P ≃* ElementaryKernelEight) ∧ ¬ frattini P ≤ center P,
    RankSevenNonabelianFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := fun P => Group.rank P = 7 ∧ ¬ frattini P ≤ center P) (by
      rintro P hP ⟨hr, hn⟩
      by_cases hcomm : IsMulCommutative (frattini P)
      · let : IsMulCommutative (frattini P) := hcomm
        have hΦ := (card_frattini_of_two_pow_card (n := 10) hP).2
        rw [hr] at hΦ
        rcases order_eight_abelian_models (frattini P) hΦ with hc | hm | he
        · exact ⟨0, hr, hc, hn⟩
        · exact ⟨1, hr, hm, hn⟩
        · exact ⟨2, hr, he, hn⟩
      · exact ⟨3, hr, hcomm⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rank_seven_cyclic_frattini_le
    (Nat.add_le_add order1024_rank_seven_mixed_abelian_frattini_classes_le
      (Nat.add_le_add order1024_rank_seven_elementary_noncentral_frattini_classes_le
        order1024_rank_seven_nonabelian_frattini_classes_le))).trans_eq (by decide +kernel))

/-- At most 9,035,305,195,293,553 groups of order 1024 have generator rank seven. -/
theorem order1024_rank_seven_classes_le :
    gWith (fun P => Group.rank P = 7) 1024 ≤ 9035305195293553 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = 7 ∧ frattini P ≤ center P,
      fun P => Group.rank P = 7 ∧ ¬ frattini P ≤ center P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun P => Group.rank P = 7) (by
    intro P _ hr
    by_cases hΦ : frattini P ≤ center P
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add order1024_rank_seven_central_frattini_classes_le
    order1024_rank_seven_noncentral_classes_le).trans_eq (by decide))

/-- The remaining order-1024 count involves only noncentral Frattini groups
with generator ranks four, five, or six. -/
theorem order1024_le_two_pow56_of_middle_ranks
    (hRest : gWith (fun P => (4 ≤ Group.rank P ∧ Group.rank P ≤ 6) ∧ ¬ frattini P ≤ center P)
      1024 ≤ 29282848841062326) : g 1024 ≤ 2 ^ 56 := by
  let F : Fin 5 → FiniteGrp.{0} → Prop := ![fun P => Group.rank P ≤ 3 ∨ 9 ≤ Group.rank P,
    fun P => frattini P ≤ center P,
    fun P => Group.rank P = 7 ∧ ¬ frattini P ≤ center P,
    fun P => Group.rank P = 8 ∧ ¬ frattini P ≤ center P,
    fun P => (4 ≤ Group.rank P ∧ Group.rank P ≤ 6) ∧ ¬ frattini P ≤ center P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun _ => True) (by
    intro P _ _
    by_cases hout : Group.rank P ≤ 3 ∨ 9 ≤ Group.rank P
    · exact ⟨0, hout⟩
    by_cases hΦ : frattini P ≤ center P
    · exact ⟨1, hΦ⟩
    by_cases h7 : Group.rank P = 7
    · exact ⟨2, h7, hΦ⟩
    by_cases h8 : Group.rank P = 8
    · exact ⟨3, h8, hΦ⟩
    · exact ⟨4, (show 4 ≤ Group.rank P ∧ Group.rank P ≤ 6 by omega), hΦ⟩)
  have hg : g 1024 = gWith (fun _ => True) 1024 := by simp [g, gWith]
  rw [hg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_outer_rank_classes_le
    (Nat.add_le_add order1024_central_frattini_classes_le
      (Nat.add_le_add order1024_rank_seven_noncentral_classes_le
        (Nat.add_le_add order1024_rank_eight_noncentral_frattini_classes_le hRest)))).trans_eq (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_seven_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_seven_classes_le

/-- info: 'Erdos1160.order1024_le_two_pow56_of_middle_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_le_two_pow56_of_middle_ranks
