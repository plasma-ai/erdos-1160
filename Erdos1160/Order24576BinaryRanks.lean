module

public import Erdos1160.Order6144PositiveQuotientCount
public import Erdos1160.Order6144NormalSylow
import all Erdos1160.Order6144NormalSylow
import all Erdos1160.Order6144RankSixCentralParents
import all Erdos1160.Order6144FullParentCount
import Erdos1160.FrattiniNoncentralIndexTwoCount

import all Erdos1160.Order24576MixedSylowCount
import Erdos1160.Order4096SparseRankFive
import Erdos1160.Order4096WeightedParentRanks
import Erdos1160.Order12288NormalSylowRankFive
import Erdos1160.ClassTwoKernelConvolutionCount
import all Erdos1160.RankFourChildDepthHistogram

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem parent_or_large_second_layer (E : FiniteGrp.{0}) (hE : Nat.card E = 8192)
    (hn : ¬ frattini E ≤ center E) :
    (∃ L : FiniteGrp.{0}, Nat.card L = 4096 ∧ Group.rank L + 1 = Group.rank E ∧
      HasFrattiniIndexTwoKernel L E) ∨
      ∃ t : ℕ, 1 ≤ t ∧ 2 * Group.rank E + t ≤ 13 ∧
        Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 ^ t := by
  let d := Group.rank E
  let N := frattini E
  let T := exponentTwoLayer N
  have hE' : Nat.card E = 2 ^ 13 := hE
  let hp := IsPGroup.of_card (p := 2) hE'
  obtain ⟨hd, hN⟩ := card_frattini_of_two_pow_card hE'
  obtain ⟨k, hk⟩ := ((hp.to_subgroup N).to_quotient (T.subgroupOf N)).exists_card_eq
  change T.relIndex N = 2 ^ k at hk
  obtain ⟨t, ht⟩ := (hp.to_subgroup T).exists_card_eq
  have hsum := T.relIndex_mul_card N
  rw [inf_eq_left.mpr (exponentTwoLayer_le N), hk, ht, ← pow_add, hN] at hsum
  have hsum' := Nat.pow_right_injective (by decide : 1 < 2) hsum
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
  by_cases hkd : k < d
  · left
    obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini_of_layer_index hp k hk hkd
    have hH : Nat.card H = 4096 := by
      have h := H.card_mul_index
      rw [hi, hE] at h
      omega
    have hf : Nat.card (frattini H) = 2 ^ (13 - d) :=
      (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
        (hm ▸ hN)
    obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 12) hH
    have hsub := Nat.pow_right_injective (by decide : 1 < 2) (he.symm.trans hf)
    exact ⟨FiniteGrp.of H, hH, by change Group.rank H + 1 = d; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩
  · right
    refine ⟨t, by omega, ?_, ?_⟩
    · change 2 * d + t ≤ 13
      omega
    · rwa [exponentTwoLayer_top_eq_frattini hp]

private def order8192NoncentralFiberCap (d : ℕ) : ℕ :=
  (2 ^ ((13 - d) * (d - 1)) * (2 ^ (13 - d - 1)) ^ 2) / 4096

private theorem order8192_noncentral_fiber_le (L : FiniteGrp.{0}) (hL : Nat.card L = 4096)
    {d : ℕ} (hr : Group.rank L + 1 = d) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) 8192 ≤ order8192NoncentralFiberCap d := by
  have hΦ : Nat.card (frattini L) = 2 ^ (13 - d) := by
    rw [(card_frattini_of_two_pow_card (n := 12) hL).2]
    congr 1
    omega
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  obtain ⟨k, hk⟩ := card_dvd_of_le hlt.le
  have htwo : 2 ≤ k := by
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, Nat.mul_zero] at hk
      exact Nat.card_pos.ne' hk
    have hk1 : k ≠ 1 := by
      intro ho
      rw [ho, Nat.mul_one] at hk
      exact (card_lt_of_lt hlt).ne hk.symm
    omega
  have hcard : Nat.card C * 2 ≤ Nat.card (frattini L) := by
    rw [hk]
    exact Nat.mul_le_mul_left _ htwo
  have hz : 0 < 13 - d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hΦ
    have hlt' : Nat.card C < 1 := (card_lt_of_lt hlt).trans_eq hΦ
    exact (not_lt_of_ge (show 1 ≤ Nat.card C from Nat.card_pos)) hlt'
  have hC : Nat.card C ≤ 2 ^ (13 - d - 1) := by
    have he : 2 ^ (13 - d) = 2 ^ (13 - d - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hΦ, he] at hcard
    exact Nat.le_of_mul_le_mul_right hcard (by decide)
  have h := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (p := 2) (n := 12) hL) hn
  rw [hL, hΦ, show Group.rank L = d - 1 by omega, ← pow_mul, show 2 * 4096 = 8192 by decide] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 2)))

/-- A noncentral rank-five kernel with third layer of order eight is the remaining profile. -/
def Order8192RankFiveThirdLayerEight (G : FiniteGrp.{0}) : Prop :=
  Group.rank G = 5 ∧ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 8

private def parentFamily (d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ L : FiniteGrp.{0}, Nat.card L = 4096 ∧ Group.rank L + 1 = d ∧ HasFrattiniIndexTwoKernel L E

private def normalParentRankCap (d : ℕ) : ℕ :=
  if d = 5 then 491614007888627034579837567729608
  else if d = 7 then 744231695136544637606700999770112
  else if d = 8 then 1555682807577722455692060655616
  else order4096RankCap d

private theorem normal_parent_rank_le (d : ℕ) (hd : d ≤ 12) :
    gWith (fun G => Group.rank G = d) 4096 ≤ normalParentRankCap d := by
  by_cases h : d = 5
  · subst d; exact order4096_rank_five_sparse_le
  rw [normalParentRankCap, ite_eq_right h]
  by_cases h7 : d = 7
  · subst d; exact order4096_rank_seven_weighted_parents_le
  rw [ite_eq_right h7]
  by_cases h8 : d = 8
  · subst d; exact order4096_rank_eight_weighted_parents_le
  rw [ite_eq_right h8]
  exact order4096_rank_le d hd

private def parentCap (d : ℕ) : ℕ :=
  centralFrattiniRankBound 12 (d - 1) * 2 ^ ((13 - d) * d) +
    normalParentRankCap (d - 1) * order8192NoncentralFiberCap d

private theorem parent_count_le (d : ℕ) (hm : 1 ≤ d) (hd : d ≤ 13) :
    gWith (parentFamily d) 8192 ≤ parentCap d := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = d - 1 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let V (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 4096 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![V true, V false]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 8192) (P := parentFamily d) (by
    rintro E _ ⟨L, hL, hr, he⟩
    by_cases hc : frattini L ≤ center L
    · exact ⟨0, L, hL, ⟨by omega, hc⟩, he⟩
    · exact ⟨1, L, hL, ⟨by omega, hc⟩, he⟩)
  rw [Fin.sum_univ_two] at hcover
  have hsum (b : Bool) (c : ℕ) (hb : ∀ L : FiniteGrp.{0}, Nat.card L = 4096 → R b L →
      gWith (HasFrattiniIndexTwoKernel L) 8192 ≤ c) :
      gWith (V b) 8192 ≤ gWith (R b) 4096 * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) 4096 8192 c _ hb
    rintro L L' E e ⟨H, hi, hΦ, ⟨u⟩⟩
    exact ⟨H, hi, hΦ, ⟨e.trans u⟩⟩
  have hcent := hsum true (2 ^ ((13 - d) * d)) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) (n := 12) hL)
    rw [hL, (card_frattini_of_two_pow_card (n := 12) hL).2, hr.1,
      show 12 - (d - 1) = 13 - d by omega, show d - 1 + 1 = d by omega,
      ← pow_mul, show 2 * 4096 = 8192 by decide] at h
    exact h)
  have hnon := hsum false (order8192NoncentralFiberCap d) fun L hL hr =>
    order8192_noncentral_fiber_le L hL (by have := hr.1; omega) hr.2
  have hc : gWith (R true) 4096 ≤ centralFrattiniRankBound 12 (d - 1) :=
    central_frattini_rank_classes_le 12 (d - 1) (by omega)
  have hn : gWith (R false) 4096 ≤ normalParentRankCap (d - 1) :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans (normal_parent_rank_le _ (by omega))
  exact hcover.trans (Nat.add_le_add (hcent.trans (Nat.mul_le_mul_right _ hc))
    (hnon.trans (Nat.mul_le_mul_right _ hn)))

private def smallThirdCap (d s : ℕ) : ℕ :=
  Higman.classTwoKernelConvolutionBound d (13 - d - s) *
    2 ^ (s * ((d + 1).choose 2 + (12 - d - s) * d) + d * s.choose 2)

private def smallThirdFamily (d s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  Group.rank G = d ∧ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s

private theorem small_third_le (d s : ℕ) (hds : d + s < 13) :
    gWith (smallThirdFamily d s) 8192 ≤ smallThirdCap d s := by
  have h := rank_profile_le_class_two_positive_quotient_of_bound d (12 - d - s) s _
    (Higman.central_elementary_square_count_rank_le_convolution d (12 - d - s + 1))
  have he : d + (12 - d - s + 1) + s = 13 := by omega
  rw [he] at h
  unfold smallThirdFamily
  simpa only [smallThirdCap, smallThirdFamily, show (2 : ℕ) ^ 13 = 8192 by decide, show 12 - d - s + 1 = 13 - d - s by omega] using h

private noncomputable def smallRanks (d : ℕ) : ℕ :=
  if d ≤ 3 then order4096RankCap d * 2 ^ ((d + 1).choose 2 + (11 - d) * d)
  else ∑ j : Fin 68, ((RankFourChildKeys.dimensionHistogram j).map
    (fun p => p.2 * rankFourDepthWeight 6 p.1)).sum

private theorem small_rank_le (d : ℕ) (hd : d ≤ 4) :
    gWith (fun G => Group.rank G = d) 8192 ≤ smallRanks d := by
  by_cases h : d ≤ 3
  · have hc := rank_two_group_classes_le_positive_quotient_mul d (11 - d) 1
    rw [show d + (11 - d + 1) = 12 by omega] at hc
    simp only [show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero, Nat.add_zero, Nat.one_mul,
      show (2 : ℕ) ^ 12 = 4096 by decide, show (2 : ℕ) ^ (12 + 1) = 8192 by decide] at hc
    rw [smallRanks, ite_eq_left h]
    exact hc.trans (Nat.mul_le_mul_right _ (order4096_rank_le d (by omega)))
  · have he : d = 4 := by omega
    subst d
    exact RankFourChildKeys.rank_four_le_depth_histogram 6

end Erdos1160
