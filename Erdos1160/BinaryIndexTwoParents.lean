module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Rank

import Erdos1160.BinarySquareBasisSupport
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.ClassTwoKernelConvolutionCount
import Erdos1160.FrattiniNoncentralIndexTwoCount
import Erdos1160.FrattiniSquareParentLayer
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalThreeRankCount
import Erdos1160.NormalSylowTwoClassTwoRankBudget
import Erdos1160.Order24576Count
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.RankClassTwoPositiveQuotient
import Erdos1160.RestrictedKernelCount
import Erdos1160.SparseSquareDescendantBound
import Mathlib.Tactic.FinCases

/-!
# Binary rank bounds from index-two parents

A noncentral Frattini subgroup reduces the count to index-two parents
unless the third layer is small relative to the generator rank.
-/

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160.BinaryParents

private def parentFamily (a d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ (a - 1) ∧ Group.rank L + 1 = d ∧
    HasFrattiniIndexTwoKernel L E

private theorem binary_parent_of_same_frattini (a : ℕ) (ha : 1 ≤ a)
    (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a)
    (H : Subgroup E) (hi : H.index = 2) (hm : (frattini H).map H.subtype = frattini E) :
    parentFamily a (Group.rank E) E := by
  have hH : Nat.card H = 2 ^ (a - 1) := by
    have h := H.card_mul_index
    have hpow : 2 ^ a = (2 : ℕ) ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [hi, hE, hpow] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide) h
  have hf : Nat.card (frattini H) = 2 ^ (a - Group.rank E) :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ (card_frattini_of_two_pow_card hE).2)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2) (he.symm.trans hf)
  have hr := (card_frattini_of_two_pow_card hE).1
  exact ⟨FiniteGrp.of H, hH, by change Group.rank H + 1 = Group.rank E; omega,
    H, hi, hm, ⟨MulEquiv.refl H⟩⟩

private theorem parent_or_large_second_layer (a : ℕ) (ha : 1 ≤ a)
    (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a) (hn : ¬ frattini E ≤ center E) :
    parentFamily a (Group.rank E) E ∨
      ∃ t : ℕ, 1 ≤ t ∧ 2 * Group.rank E + t ≤ a ∧
        Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 ^ t := by
  let d := Group.rank E
  let N := frattini E
  let T := exponentTwoLayer N
  let hp := IsPGroup.of_card (p := 2) hE
  obtain ⟨hd, hN⟩ := card_frattini_of_two_pow_card hE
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
  · obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini_of_layer_index hp k hk hkd
    exact Or.inl (binary_parent_of_same_frattini a ha E hE H hi hm)
  · right
    refine ⟨t, by omega, ?_, ?_⟩
    · change 2 * d + t ≤ a
      omega
    · rwa [exponentTwoLayer_top_eq_frattini hp]

private def noncentralFiberCap (a d : ℕ) : ℕ :=
  (2 ^ ((a - d) * (d - 1)) * (2 ^ (a - d - 1)) ^ 2) / 2 ^ (a - 1)

private theorem noncentral_fiber_le (a d : ℕ) (ha : 1 ≤ a) (L : FiniteGrp.{0})
    (hL : Nat.card L = 2 ^ (a - 1)) (hr : Group.rank L + 1 = d) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 ^ a) ≤ noncentralFiberCap a d := by
  have hΦ : Nat.card (frattini L) = 2 ^ (a - d) := by
    rw [(card_frattini_of_two_pow_card hL).2]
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
  have hz : 0 < a - d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hΦ
    have hlt' : Nat.card C < 1 := (card_lt_of_lt hlt).trans_eq hΦ
    exact (not_lt_of_ge (show 1 ≤ Nat.card C from Nat.card_pos)) hlt'
  have hC : Nat.card C ≤ 2 ^ (a - d - 1) := by
    have he : 2 ^ (a - d) = 2 ^ (a - d - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hΦ, he] at hcard
    exact Nat.le_of_mul_le_mul_right hcard (by decide)
  have h := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (p := 2) hL) hn
  have hpow : 2 * (2 : ℕ) ^ (a - 1) = 2 ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [hL, hΦ, show Group.rank L = d - 1 by omega, ← pow_mul, hpow] at h
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 2)))

private def parentCap (a d B : ℕ) : ℕ :=
  centralFrattiniRankBound (a - 1) (d - 1) * 2 ^ ((a - d) * d) +
    B * noncentralFiberCap a d

private theorem parent_count_le (a d B : ℕ) (hm : 1 ≤ d) (hd : d ≤ a)
    (hB : gWith (fun L => Group.rank L = d - 1 ∧ ¬ frattini L ≤ center L) (2 ^ (a - 1)) ≤ B) :
    gWith (parentFamily a d) (2 ^ a) ≤ parentCap a d B := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = d - 1 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let V (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 2 ^ (a - 1) ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![V true, V false]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a) (P := parentFamily a d) (by
    rintro E _ ⟨L, hL, hr, he⟩
    by_cases hc : frattini L ≤ center L
    · exact ⟨0, L, hL, ⟨by omega, hc⟩, he⟩
    · exact ⟨1, L, hL, ⟨by omega, hc⟩, he⟩)
  rw [Fin.sum_univ_two] at hcover
  have hsum (b : Bool) (c : ℕ) (hb : ∀ L : FiniteGrp.{0}, Nat.card L = 2 ^ (a - 1) → R b L →
      gWith (HasFrattiniIndexTwoKernel L) (2 ^ a) ≤ c) :
      gWith (V b) (2 ^ a) ≤ gWith (R b) (2 ^ (a - 1)) * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) _ _ c _ hb
    rintro L L' E e ⟨H, hi, hΦ, ⟨u⟩⟩
    exact ⟨H, hi, hΦ, ⟨e.trans u⟩⟩
  have hcent := hsum true (2 ^ ((a - d) * d)) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) hL)
    have hpow : 2 * (2 : ℕ) ^ (a - 1) = 2 ^ a := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ a by omega)]
    rw [hL, (card_frattini_of_two_pow_card hL).2, hr.1,
      show a - 1 - (d - 1) = a - d by omega, show d - 1 + 1 = d by omega, ← pow_mul, hpow] at h
    exact h)
  have hnon := hsum false (noncentralFiberCap a d) fun L hL hr =>
    noncentral_fiber_le a d (by omega) L hL (by have := hr.1; omega) hr.2
  have hc : gWith (R true) (2 ^ (a - 1)) ≤ centralFrattiniRankBound (a - 1) (d - 1) :=
    central_frattini_rank_classes_le (a - 1) (d - 1) (by omega)
  exact hcover.trans (Nat.add_le_add (hcent.trans (Nat.mul_le_mul_right _ hc))
    (hnon.trans (Nat.mul_le_mul_right _ hB)))

private def smallThirdCap (a d s : ℕ) : ℕ :=
  Higman.classTwoKernelConvolutionBound d (a - d - s) *
    2 ^ (s * ((d + 1).choose 2 + (a - 1 - d - s) * d) + d * s.choose 2)

private def smallThirdFamily (d s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  Group.rank G = d ∧ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s

private theorem small_third_le (a d s : ℕ) (hds : d + s < a) :
    gWith (smallThirdFamily d s) (2 ^ a) ≤ smallThirdCap a d s := by
  have h := rank_profile_le_class_two_positive_quotient_of_bound d (a - 1 - d - s) s _
    (Higman.central_elementary_square_count_rank_le_convolution d (a - 1 - d - s + 1))
  have he : d + (a - 1 - d - s + 1) + s = a := by omega
  rw [he] at h
  change gWith (fun G => Group.rank G = d ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s) (2 ^ a) ≤ _
  simpa only [smallThirdCap, show a - 1 - d - s + 1 = a - d - s by omega] using h

private def residualFamily (a d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  Group.rank E = d ∧ ¬ frattini E ≤ center E ∧ ¬ parentFamily a d E

private theorem residual_third_layer (a d : ℕ) (ha : 1 ≤ a) (E : FiniteGrp.{0})
    (hE : Nat.card E = 2 ^ a) (h : residualFamily a d E) :
    ∃ s, 1 ≤ s ∧ 2 * d + s ≤ a ∧ smallThirdFamily d s E := by
  obtain ⟨hr, hn, hp⟩ := h
  rcases parent_or_large_second_layer a ha E hE hn with hparent | ⟨s, hs, hds, hT⟩
  · exact (hp (hr ▸ hparent)).elim
  · exact ⟨s, hs, hr ▸ hds, hr, hT⟩

private theorem residual_empty (a d : ℕ) (ha : 1 ≤ a) (hd : a ≤ 2 * d) :
    gWith (residualFamily a d) (2 ^ a) ≤ 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 2 ^ a ∧ residualFamily a d G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro E ⟨hE, h⟩
    obtain ⟨s, hs, hds, _⟩ := residual_third_layer a d ha E hE h
    omega
  simp [gWith, he]

private theorem noncentral_rank_le (a d B S : ℕ) (hd : 1 ≤ d) (hda : d ≤ a)
    (hB : gWith (fun L => Group.rank L = d - 1 ∧ ¬ frattini L ≤ center L) (2 ^ (a - 1)) ≤ B)
    (hS : gWith (residualFamily a d) (2 ^ a) ≤ S) :
    gWith (fun E => Group.rank E = d ∧ ¬ frattini E ≤ center E) (2 ^ a) ≤ parentCap a d B + S := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![parentFamily a d, residualFamily a d]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a)
    (P := fun E => Group.rank E = d ∧ ¬ frattini E ≤ center E) (by
      rintro E _ ⟨hr, hn⟩
      by_cases hp : parentFamily a d E
      · exact ⟨0, hp⟩
      · exact ⟨1, hr, hn, hp⟩)
  rw [Fin.sum_univ_two] at hc
  exact hc.trans (Nat.add_le_add (parent_count_le a d B hd hda hB) hS)

private theorem binary_rank_le (a d B S : ℕ) (hd : 1 ≤ d) (hda : d ≤ a)
    (hB : gWith (fun L => Group.rank L = d - 1 ∧ ¬ frattini L ≤ center L) (2 ^ (a - 1)) ≤ B)
    (hS : gWith (residualFamily a d) (2 ^ a) ≤ S) :
    gWith (fun E => Group.rank E = d) (2 ^ a) ≤
      centralFrattiniRankBound a d + (parentCap a d B + S) := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => Group.rank G = d ∧ frattini G ≤ center G,
      fun G => Group.rank G = d ∧ ¬ frattini G ≤ center G]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a)
    (P := fun E => Group.rank E = d) (by
      intro E _ hr
      by_cases hn : frattini E ≤ center E
      · exact ⟨0, hr, hn⟩
      · exact ⟨1, hr, hn⟩)
  rw [Fin.sum_univ_two] at hc
  exact hc.trans (Nat.add_le_add (central_frattini_rank_classes_le a d hda)
    (noncentral_rank_le a d B S hd hda hB hS))

private def residualLayerCap (a d s : ℕ) : ℕ :=
  if a = 2 * d + s then 2 ^ (d * (d - 1) + (s * (d * d) + d * s.choose 2))
  else smallThirdCap a d s

private def residualCap (a d : ℕ) : ℕ :=
  ∑ i : Fin (a - 2 * d), residualLayerCap a d (i.val + 1)

/-- Only the last possible layer needs the square-basis estimate. -/
private theorem residual_le (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    gWith (residualFamily a d) (2 ^ a) ≤ residualCap a d := by
  let F (i : Fin (a - 2 * d)) (G : FiniteGrp.{0}) :=
    residualFamily a d G ∧ smallThirdFamily d (i.val + 1) G
  have hcov := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a) (P := residualFamily a d) (by
    intro G hG h
    obtain ⟨s, hs, hds, ht⟩ := residual_third_layer a d ha G hG h
    exact ⟨⟨s - 1, by omega⟩, h, by simpa only [Nat.sub_add_cancel hs] using ht⟩)
  apply hcov.trans
  unfold residualCap
  apply Finset.sum_le_sum
  intro i _
  unfold residualLayerCap
  split
  · rename_i he
    have h := sparse_square_descendants_le_uniform d (i.val + 1)
    rw [← he] at h
    apply le_trans ?_ h
    apply Higman.gWith_le_of_order_cover
    rintro E hE ⟨⟨hr, _, hp⟩, _, ht⟩
    refine ⟨hr, ht, ?_⟩
    intro H hi hm
    exact hp (hr ▸ binary_parent_of_same_frattini a ha E hE H hi hm)
  · exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans
      (small_third_le a d (i.val + 1) (by omega))

end Erdos1160.BinaryParents
