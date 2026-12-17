module

public import Erdos1160.Order6144RankSixCentralParents
public import Erdos1160.FrattiniSquareParentLayer
import Erdos1160.RankClassTwoQuotient
import Erdos1160.Order1024RankFourBarCount
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem rank_five_index_two_parent_of_layer (E : FiniteGrp.{0}) (hE : Nat.card E = 2048)
    (hr : Group.rank E = 5) (k : ℕ) (hk : (exponentTwoLayer (frattini E)).relIndex (frattini E) = 2 ^ k)
    (hkr : k < 5) :
    ∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧ Group.rank L = 4 ∧ HasFrattiniIndexTwoKernel L E := by
  have hΦ : Nat.card (frattini E) = 64 := by
    rw [(card_frattini_of_two_pow_card (n := 11) hE).2, hr]; decide
  obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini_of_layer_index (IsPGroup.of_card (p := 2) (n := 11) hE)
    k hk (by omega)
  have hH : Nat.card H = 1024 := by
    have h := H.card_mul_index
    rw [hi, hE] at h
    omega
  have hf : Nat.card (frattini H) = 64 :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ hΦ)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 10) hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2)
    (show 2 ^ (10 - Group.rank H) = 2 ^ 6 from he.symm.trans hf)
  exact ⟨FiniteGrp.of H, hH, by change Group.rank H = 4; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩

private theorem rank_four_parent_fiber (L : FiniteGrp.{0}) (hL : Nat.card L = 1024)
    (hr : Group.rank L = 4) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ 2 ^ 24 := by
  have hΦ : Nat.card (frattini L) = 64 := by
    rw [(card_frattini_of_two_pow_card (n := 10) hL).2, hr]; decide
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  have hsm : Nat.card C ≤ 32 := by
    have h := card_lt_of_lt hlt
    obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
    have hh : 2 ≤ m := by
      by_contra! h'
      interval_cases m <;> simp_all
    have hle := Nat.mul_le_mul_left (Nat.card C) hh
    omega
  have h := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (p := 2) (n := 10) hL) hn
  have hb : Nat.card (frattini L ⊓ center L : Subgroup L) ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left hsm _
  rw [hL, hr, hΦ, show 2 * 1024 = 2048 by decide] at h
  omega

private theorem rank_five_parent_or_third_layer (E : FiniteGrp.{0}) (hE : Nat.card E = 2048)
    (hr : Group.rank E = 5) (hn : ¬ frattini E ≤ center E) :
    (∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧ Group.rank L = 4 ∧ HasFrattiniIndexTwoKernel L E) ∨
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 := by
  let hp := IsPGroup.of_card (p := 2) (n := 11) hE
  let N := frattini E
  let T := exponentTwoLayer N
  have hN : Nat.card N = 64 := by rw [(card_frattini_of_two_pow_card (n := 11) hE).2, hr]; decide
  obtain ⟨k, hk⟩ := ((hp.to_subgroup N).to_quotient (T.subgroupOf N)).exists_card_eq
  change T.relIndex N = 2 ^ k at hk
  by_cases hkr : k < 5
  · exact Or.inl (rank_five_index_two_parent_of_layer E hE hr k hk hkr)
  right
  rw [exponentTwoLayer_top_eq_frattini hp]
  change Nat.card T = 2
  obtain ⟨t, ht⟩ := (hp.to_subgroup T).exists_card_eq
  have hm := T.relIndex_mul_card N
  rw [inf_eq_left.mpr (exponentTwoLayer_le N), hk, ht, ← pow_add, hN] at hm
  have hsum := Nat.pow_right_injective (by decide : 1 < 2) (show 2 ^ (k + t) = 2 ^ 6 from hm)
  have ht0 : t ≠ 0 := by
    intro he
    have hT : T = ⊥ := Subgroup.card_eq_one.mp (by simpa only [he, pow_zero] using ht)
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hh : ⁅x, y⁆ ∈ T := mem_sup_left (commutator_mem_commutator hx (mem_top y))
    rw [hT, mem_bot] at hh
    exact (commutatorElement_eq_one_iff_mul_comm.mp hh).symm
  simpa only [show t = 1 by omega, pow_one] using ht

private theorem order2048_rank_five_noncentral_le :
    order2048NoncentralRankCount 5 ≤ 31960856480613347073458176 := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = 4 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let P (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 1024 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let T (E : FiniteGrp.{0}) := Group.rank E = 5 ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![P false, P true, T]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 2048)
    (P := fun E => ¬ Order2048CoveredNormalKernel E ∧ Group.rank E = 5) (by
      rintro E hE ⟨hn, hr⟩
      rcases rank_five_parent_or_third_layer E hE hr (fun h => hn (Or.inr h)) with h | ht
      · obtain ⟨L, hL, hrL, h⟩ := h
        by_cases hc : frattini L ≤ center L
        · exact ⟨1, L, hL, ⟨hrL, hc⟩, h⟩
        · exact ⟨0, L, hL, ⟨hrL, hc⟩, h⟩
      · exact ⟨2, hr, ht⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hcover
  have hsum (b : Bool) (c : ℕ) (hc : ∀ L : FiniteGrp.{0}, Nat.card L = 1024 → R b L →
      gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ c) :
      gWith (P b) 2048 ≤ gWith (R b) 1024 * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) 1024 2048 c _ hc
    rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  have h0 := hsum false (2 ^ 24) (fun L hL hr => rank_four_parent_fiber L hL hr.1 hr.2)
  have h1 := hsum true (2 ^ 30) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) (n := 10) hL)
    rw [hL, (card_frattini_of_two_pow_card (n := 10) hL).2, hr.1] at h
    exact h)
  have hr0 : gWith (R false) 1024 ≤ 71603384066506752 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans order1024_rank_four_le_71603384066506752
  have hr1 : gWith (R true) 1024 ≤ 123179775437616 :=
    (central_frattini_rank_classes_le 10 4 (by decide)).trans_eq (by decide +kernel)
  have ht : gWith T 2048 ≤ 30627287763040308727644160 :=
    (rank_two_group_classes_profile_le_classTwo_quotient 5 5 1).trans_eq (by decide +kernel)
  exact hcover.trans ((Nat.add_le_add (h0.trans (Nat.mul_le_mul_right _ hr0))
    (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hr1)) ht)).trans_eq (by decide +kernel))

/-- The index-two parent count and third-layer quotient count cover the last
noncentral Frattini stratum of order 2048. -/
theorem order6144_full_count_le : g 6144 ≤ 5387743320221115365248851968 := by
  have h := order6144_count_le_single_middle_rank
  have h5 := order2048_rank_five_noncentral_le
  omega

end Erdos1160
