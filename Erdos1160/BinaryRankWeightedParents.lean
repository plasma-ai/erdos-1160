module

public import Erdos1160.FrattiniSquareParentCount
public import Erdos1160.FrattiniNoncentralIndexTwoCount
public import Erdos1160.CentralFrattiniRankCount
public import Erdos1160.AbelianCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup Finset

namespace Erdos1160

private theorem four_le_center_index_of_nonabelian (L : FiniteGrp.{0})
    (hp : IsPGroup 2 L) (hn : ¬ IsAbelian L) : 4 ≤ (center L).index := by
  by_contra! h
  obtain ⟨k, hk⟩ := (hp.to_quotient (center L)).exists_card_eq
  change (center L).index = 2 ^ k at hk
  have hk2 : k < 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  let : IsCyclic (L ⧸ center L) := by
    apply isCyclic_of_card_dvd_prime (p := 2)
    change (center L).index ∣ 2
    interval_cases k <;> rw [hk] <;> decide
  exact hn (isMulCommutative_of_isCyclic_quotient_center_self L).is_comm.comm

private theorem nonabelian_parent_fiber_le (L : FiniteGrp.{0})
    (hp : IsPGroup 2 L) (hn : ¬ IsAbelian L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L) ≤
      Nat.card (frattini L) ^ (Group.rank L + 1) / 4 := by
  have h := gWith_frattini_index_two_mul_center_index_le_fixed_square L hp
  have hK := Nat.le_of_dvd (pow_pos Nat.card_pos _) (card_ker_frattiniQuotientMulAut_dvd L)
  have hC := card_le_of_le (inf_le_left : frattini L ⊓ center L ≤ frattini L)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [pow_succ]
  exact ((Nat.mul_le_mul_left _ (four_le_center_index_of_nonabelian L hp hn)).trans h).trans
    (Nat.mul_le_mul hK hC)

private theorem noncentral_parent_fiber_le (L : FiniteGrp.{0})
    (hp : IsPGroup 2 L) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L) ≤
      (Nat.card (frattini L) ^ Group.rank L * (Nat.card (frattini L) / 2) ^ 2) / Nat.card L := by
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
  have hm2 : 2 ≤ m := by
    have h := card_lt_of_lt hlt
    by_contra! hh
    interval_cases m <;> simp_all
  have hc : Nat.card C ≤ Nat.card (frattini L) / 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (hm ▸ Nat.mul_le_mul_left (Nat.card C) hm2)
  exact (Nat.le_div_iff_mul_le Nat.card_pos).mpr
    ((gWith_frattini_index_two_mul_card_le_noncentral L hp hn).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)))

/-- Separate the noncentral Frattini parents when their extension counts have already been summed. -/
theorem binary_rank_count_le_of_noncentral_parents (d t W : ℕ) (ht : t < d + 1)
    (hW : gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ (d + t) ∧
      (Group.rank L = d ∧ ¬ frattini L ≤ center L) ∧ HasFrattiniIndexTwoKernel L E)
        (2 ^ (d + t + 1)) ≤ W) :
    gWith (fun E => Group.rank E = d + 1) (2 ^ (d + t + 1)) ≤
      (d + t + 1) ^ (d + t + 1) * (2 ^ t) ^ (d + 1) +
      centralFrattiniRankBound (d + t) d * ((2 ^ t) ^ (d + 1) / 4) + W := by
  let R : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun L => Group.rank L = d ∧ IsAbelian L,
      fun L => Group.rank L = d ∧ frattini L ≤ center L ∧ ¬ IsAbelian L,
      fun L => Group.rank L = d ∧ ¬ frattini L ≤ center L]
  let P (i : Fin 3) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ (d + t) ∧
    R i L ∧ HasFrattiniIndexTwoKernel L E
  have hcover := Higman.gWith_le_sum_of_order_cover P (n := 2 ^ (d + t + 1))
    (P := fun E => Group.rank E = d + 1) (by
      intro E hE hr
      have hp := IsPGroup.of_card (p := 2) hE
      have hΦ := (card_frattini_of_two_pow_card hE).2
      rw [hr, show d + t + 1 - (d + 1) = t by omega] at hΦ
      obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini hp t hΦ (hr ▸ ht)
      have hH : Nat.card H = 2 ^ (d + t) := by
        have h := H.card_mul_index
        rw [hi, hE, pow_succ] at h
        omega
      have hf : Nat.card (frattini H) = 2 ^ t :=
        (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
          (hm ▸ hΦ)
      obtain ⟨hle, hpow⟩ := card_frattini_of_two_pow_card hH
      have hsub := Nat.pow_right_injective (by decide : 1 < 2) (hpow.symm.trans hf)
      have hrH : Group.rank H = d := by omega
      have hparent : HasFrattiniIndexTwoKernel (FiniteGrp.of H) E := ⟨H, hi, hm, ⟨MulEquiv.refl H⟩⟩
      by_cases ha : IsAbelian (FiniteGrp.of H)
      · exact ⟨0, FiniteGrp.of H, hH, ⟨hrH, ha⟩, hparent⟩
      by_cases hc : frattini H ≤ center H
      · exact ⟨1, FiniteGrp.of H, hH, ⟨hrH, hc, ha⟩, hparent⟩
      · exact ⟨2, FiniteGrp.of H, hH, ⟨hrH, hc⟩, hparent⟩)
  have hsum (i : Fin 3) {c b : ℕ} (hc : gWith (R i) (2 ^ (d + t)) ≤ c)
      (hb : ∀ L : FiniteGrp.{0}, Nat.card L = 2 ^ (d + t) → R i L →
        gWith (HasFrattiniIndexTwoKernel L) (2 ^ (d + t + 1)) ≤ b) :
      gWith (P i) (2 ^ (d + t + 1)) ≤ c * b := by
    apply le_trans ?_ (Nat.mul_le_mul_right _ hc)
    apply gWith_by_restricted_kernel_le (R i) (fun L E => HasFrattiniIndexTwoKernel L E) _ _ b _ hb
    rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  have ha : gWith (R 0) (2 ^ (d + t)) ≤ (d + t + 1) ^ (d + t + 1) :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans (gWith_abelian_le _)
  have hc : gWith (R 1) (2 ^ (d + t)) ≤ centralFrattiniRankBound (d + t) d :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (central_frattini_rank_classes_le _ _ (by omega))
  have hf (L : FiniteGrp.{0}) (hL : Nat.card L = 2 ^ (d + t)) (hr : Group.rank L = d) :
      Nat.card (frattini L) = 2 ^ t := by
    rw [(card_frattini_of_two_pow_card hL).2, hr, Nat.add_sub_cancel_left]
  have h0 := hsum 0 ha (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) hL)
    rw [hL, hr.1, hf L hL hr.1, mul_comm 2, ← pow_succ] at h
    exact h)
  have h1 := hsum 1 hc (by
    intro L hL hr
    have h := nonabelian_parent_fiber_le L (IsPGroup.of_card (p := 2) hL) hr.2.2
    rw [hL, hr.1, hf L hL hr.1, mul_comm 2, ← pow_succ] at h
    exact h)
  rw [Fin.sum_univ_three] at hcover
  exact hcover.trans (Nat.add_le_add (Nat.add_le_add h0 h1) hW)

/-- Count index-two parents separately according to commutativity and centrality of the Frattini subgroup. -/
theorem binary_rank_count_le_weighted_parents (d t B : ℕ) (ht : t < d + 1)
    (hB : gWith (fun L => Group.rank L = d ∧ ¬ frattini L ≤ center L) (2 ^ (d + t)) ≤ B) :
    gWith (fun E => Group.rank E = d + 1) (2 ^ (d + t + 1)) ≤
      (d + t + 1) ^ (d + t + 1) * (2 ^ t) ^ (d + 1) +
      centralFrattiniRankBound (d + t) d * ((2 ^ t) ^ (d + 1) / 4) +
      B * (((2 ^ t) ^ d * (2 ^ t / 2) ^ 2) / 2 ^ (d + t)) := by
  apply binary_rank_count_le_of_noncentral_parents d t _ ht
  refine (gWith_by_restricted_kernel_le _ (fun L E => HasFrattiniIndexTwoKernel L E)
    _ _ _ ?_ ?_).trans (Nat.mul_le_mul_right _ hB)
  · rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  · intro L hL hr
    have hf := (card_frattini_of_two_pow_card hL).2
    rw [hr.1, Nat.add_sub_cancel_left] at hf
    have h := noncentral_parent_fiber_le L (IsPGroup.of_card (p := 2) hL) hr.2
    rw [hL, hr.1, hf, mul_comm 2, ← pow_succ] at h
    exact h

end Erdos1160

/-- info: 'Erdos1160.binary_rank_count_le_weighted_parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_rank_count_le_weighted_parents
