module

public import Erdos1160.BinaryRankWeightedParents
import all Erdos1160.BinaryRankWeightedParents
import Erdos1160.JointFiniteSeedAfterAbelianRankFiveKernels
import Erdos1160.Order1024RankSixFrattiniCount
import all Erdos1160.Order3072RankWeighted
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup Finset

namespace Erdos1160

private theorem card_inf_center_le_center (L : FiniteGrp.{0}) (H : Subgroup L) :
    Nat.card (H ⊓ center L : Subgroup L) ≤ Nat.card (center H) := by
  let f (x : (H ⊓ center L : Subgroup L)) : center H :=
    ⟨⟨x.val, x.property.1⟩, mem_center_iff.mpr (fun y =>
      Subtype.ext (mem_center_iff.mp x.property.2 y.val))⟩
  exact Nat.card_le_card_of_injective f (fun x y h =>
    Subtype.ext (congrArg (fun z : center H => z.val.val) h))

private theorem order2048_noncentral_rank_five_parent_sum_le :
    gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧
      (Group.rank L = 5 ∧ ¬ frattini L ≤ center L) ∧ HasFrattiniIndexTwoKernel L E) 2048 ≤
      (57450575592237130 + 128127992635070341) * 2 ^ 23 + 833230115054813184 * 2 ^ 21 := by
  let R : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun L => (Group.rank L = 5 ∧ ¬ frattini L ≤ center L) ∧ ¬ Order1024RankFourFiveRankTwoCenterEightResidual L,
      fun L => (Group.rank L = 5 ∧ ¬ frattini L ≤ center L) ∧ Order1024AbelianRankFiveResidual L,
      fun L => (Group.rank L = 5 ∧ ¬ frattini L ≤ center L) ∧ RankFiveHigherRankCenterEightFrattini L]
  let P (i : Fin 3) (E : FiniteGrp.{0}) :=
    ∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧ R i L ∧ HasFrattiniIndexTwoKernel L E
  have hcover := Higman.gWith_le_sum_of_order_cover P (n := 2048)
    (P := fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧
      (Group.rank L = 5 ∧ ¬ frattini L ≤ center L) ∧ HasFrattiniIndexTwoKernel L E) (by
      rintro E _ ⟨L, hL, hr, hp⟩
      by_cases h : Order1024RankFourFiveRankTwoCenterEightResidual L
      · by_cases ha : IsMulCommutative (frattini L)
        · exact ⟨1, L, hL, ⟨hr, ⟨h, hr.1⟩, ha⟩, hp⟩
        · exact ⟨2, L, hL, ⟨hr, higherRankCenterEight_of_uncounted_rankFive_nonabelian hL ⟨h, hr.1⟩ ha⟩, hp⟩
      · exact ⟨0, L, hL, ⟨hr, h⟩, hp⟩)
  have hsum (i : Fin 3) {b c : ℕ} (hc : gWith (R i) 1024 ≤ c)
      (hb : ∀ L : FiniteGrp.{0}, Nat.card L = 1024 → R i L →
        gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ b) :
      gWith (P i) 2048 ≤ c * b := by
    apply le_trans ?_ (Nat.mul_le_mul_right _ hc)
    apply gWith_by_restricted_kernel_le (R i) (fun L E => HasFrattiniIndexTwoKernel L E) _ _ b _ hb
    rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  have fiber (L : FiniteGrp.{0}) (hL : Nat.card L = 1024)
      (hr : Group.rank L = 5 ∧ ¬ frattini L ≤ center L) :
      gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ 2 ^ 23 := by
    have hf := (card_frattini_of_two_pow_card (n := 10) hL).2
    rw [hr.1] at hf
    have h := noncentral_parent_fiber_le L (IsPGroup.of_card (n := 10) hL) hr.2
    rw [hL, hr.1, hf] at h
    exact h
  have h0 := hsum 0 ((Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans covered_models_le)
    (fun L hL h => fiber L hL h.1)
  have h1 := hsum 1 ((Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans
    gWith_order1024AbelianRankFiveResidual_le) (fun L hL h => fiber L hL h.1)
  have h2 := hsum 2 ((Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans
    order1024_rankFiveHigherRankCenterEightFrattini_le) (b := 2 ^ 21) (by
      intro L hL h
      have hf := (card_frattini_of_two_pow_card (n := 10) hL).2
      rw [h.1.1] at hf
      have hz := (card_inf_center_le_center L (frattini L)).trans_eq h.2.2.2
      have hb := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (n := 10) hL) h.1.2
      have hfinal := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2))
      rw [hL, hf, h.1.1] at hfinal
      change gWith (HasFrattiniIndexTwoKernel L) 2048 * 1024 ≤ 2147483648 at hfinal
      omega)
  rw [Fin.sum_univ_three] at hcover
  exact hcover.trans ((Nat.add_le_add (Nat.add_le_add h0 h1) h2).trans_eq (by decide))

/-- Rank-six binary groups of order 2048, with the center-eight Frattini parents counted separately. -/
theorem order2048_rank_six_weighted_parents_le :
    gWith (fun E => Group.rank E = 6) 2048 ≤ 5270840825375842688303104 :=
  (binary_rank_count_le_of_noncentral_parents 5 5 _ (by decide)
    order2048_noncentral_rank_five_parent_sum_le).trans_eq (by decide +kernel)

/-- Rank-seven binary groups of order 2048 counted over rank-six parents. -/
theorem order2048_rank_seven_weighted_parents_le :
    gWith (fun E => Group.rank E = 7) 2048 ≤ 175162068921410249555968 :=
  (binary_rank_count_le_weighted_parents 6 4 _ (by decide)
    order1024_rank_six_noncentral_frattini_le).trans_eq (by decide +kernel)

/-- Rank-seven binary groups of order 4096 counted over rank-six parents. -/
theorem order4096_rank_seven_weighted_parents_le :
    gWith (fun E => Group.rank E = 7) 4096 ≤ 744231695136544637606700999770112 :=
  (binary_rank_count_le_weighted_parents 6 5 _ (by decide)
    ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans order2048_rank_six_weighted_parents_le)).trans_eq (by decide +kernel)

/-- Rank-eight binary groups of order 4096 counted over rank-seven parents. -/
theorem order4096_rank_eight_weighted_parents_le :
    gWith (fun E => Group.rank E = 8) 4096 ≤ 1555682807577722455692060655616 :=
  (binary_rank_count_le_weighted_parents 7 4 _ (by decide)
    ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans order2048_rank_seven_weighted_parents_le)).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order4096_rank_seven_weighted_parents_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order4096_rank_seven_weighted_parents_le

/-- info: 'Erdos1160.order4096_rank_eight_weighted_parents_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order4096_rank_eight_weighted_parents_le
