module

public import Erdos1160.Order12288NormalSylowRankCount
import Erdos1160.ClassTwoKernelConvolutionCount
import Erdos1160.RankClassTwoPositiveQuotient
import all Erdos1160.Order12288NormalSylowRankCount
import Erdos1160.RankFourChildDepthHistogram

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem rank_five_parent_of_small_layer (E : FiniteGrp.{0}) (hE : Nat.card E = 4096)
    (hr : Group.rank E = 5) (k : ℕ) (hk : (exponentTwoLayer (frattini E)).relIndex (frattini E) = 2 ^ k)
    (hkr : k < 5) :
    ∃ L : FiniteGrp.{0}, Nat.card L = 2048 ∧ Group.rank L = 4 ∧ HasFrattiniIndexTwoKernel L E := by
  have hΦ : Nat.card (frattini E) = 128 := by
    rw [(card_frattini_of_two_pow_card (n := 12) hE).2, hr]; decide
  obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini_of_layer_index (IsPGroup.of_card (p := 2) (n := 12) hE)
    k hk (by omega)
  have hH : Nat.card H = 2048 := by
    have h := H.card_mul_index
    rw [hi, hE] at h
    omega
  have hf : Nat.card (frattini H) = 128 :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ hΦ)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 11) hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2)
    (show 2 ^ (11 - Group.rank H) = 2 ^ 7 from he.symm.trans hf)
  exact ⟨FiniteGrp.of H, hH, by change Group.rank H = 4; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩

private theorem rank_five_parent_or_small_third_layer (E : FiniteGrp.{0}) (hE : Nat.card E = 4096)
    (hr : Group.rank E = 5) (hn : ¬ frattini E ≤ center E) :
    (∃ L : FiniteGrp.{0}, Nat.card L = 2048 ∧ Group.rank L = 4 ∧ HasFrattiniIndexTwoKernel L E) ∨
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 ∨
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 4 := by
  let hp := IsPGroup.of_card (p := 2) (n := 12) hE
  let N := frattini E
  let T := exponentTwoLayer N
  have hN : Nat.card N = 128 := by rw [(card_frattini_of_two_pow_card (n := 12) hE).2, hr]; decide
  obtain ⟨k, hk⟩ := ((hp.to_subgroup N).to_quotient (T.subgroupOf N)).exists_card_eq
  change T.relIndex N = 2 ^ k at hk
  by_cases hkr : k < 5
  · exact Or.inl (rank_five_parent_of_small_layer E hE hr k hk hkr)
  right
  rw [exponentTwoLayer_top_eq_frattini hp]
  change Nat.card T = 2 ∨ Nat.card T = 4
  obtain ⟨t, ht⟩ := (hp.to_subgroup T).exists_card_eq
  have hm := T.relIndex_mul_card N
  rw [inf_eq_left.mpr (exponentTwoLayer_le N), hk, ht, ← pow_add, hN] at hm
  have hsum := Nat.pow_right_injective (by decide : 1 < 2) (show 2 ^ (k + t) = 2 ^ 7 from hm)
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
  rcases (show t = 1 ∨ t = 2 by omega) with h | h
  · exact Or.inl (by simpa only [h, pow_one] using ht)
  · exact Or.inr (by simpa only [h, show (2 : ℕ) ^ 2 = 4 by decide] using ht)

/-- Rank-five binary groups with noncentral Frattini subgroup. -/
def Order4096NoncentralRankFive (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ ¬ frattini P ≤ center P

/-- The rank-four parents and two smaller third layers count all noncentral rank-five kernels. -/
theorem order4096_noncentral_rank_five_le :
    gWith Order4096NoncentralRankFive 4096 ≤ 3367004774463760798428206678933504 := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = 4 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let P (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 2048 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let T (s : ℕ) (E : FiniteGrp.{0}) := Group.rank E = 5 ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 ^ s
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![P false, P true, T 1, T 2]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 4096)
    (P := Order4096NoncentralRankFive) (by
      rintro E hE ⟨hr, hn⟩
      rcases rank_five_parent_or_small_third_layer E hE hr hn with h | ht | ht
      · obtain ⟨L, hL, hrL, h⟩ := h
        by_cases hc : frattini L ≤ center L
        · exact ⟨1, L, hL, ⟨hrL, hc⟩, h⟩
        · exact ⟨0, L, hL, ⟨hrL, hc⟩, h⟩
      · exact ⟨2, hr, ht⟩
      · exact ⟨3, hr, ht⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hcover
  have hsum (b : Bool) (c : ℕ) (hc : ∀ L : FiniteGrp.{0}, Nat.card L = 2048 → R b L →
      gWith (HasFrattiniIndexTwoKernel L) 4096 ≤ c) :
      gWith (P b) 4096 ≤ gWith (R b) 2048 * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) 2048 4096 c _ hc
    rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  have h0 := hsum false (2 ^ 29) (fun L hL hr =>
    (noncentral_fiber_le (d := 5) L hL (by rw [hr.1]) hr.2).trans_eq (by decide +kernel))
  have h1 := hsum true (2 ^ 35) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) (n := 11) hL)
    rw [hL, (card_frattini_of_two_pow_card (n := 11) hL).2, hr.1] at h
    exact h)
  have hr0 : gWith (R false) 2048 ≤ 915618242869006891483136 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans order2048_rank_four_le_depth_histogram
  have hr1 : gWith (R true) 2048 ≤ 162200024129958201 :=
    (central_frattini_rank_classes_le 11 4 (by decide)).trans_eq (by decide +kernel)
  have hQ1 : gWith (fun G => Higman.HasCentralElementarySquares G ∧ Group.rank G = 5) 2048 ≤
      8997245402998 := (Higman.central_elementary_square_count_rank_le_convolution 5 6).trans_eq (by decide +kernel)
  have hQ2 : gWith (fun G => Higman.HasCentralElementarySquares G ∧ Group.rank G = 5) 1024 ≤
      76112008692 := (Higman.central_elementary_square_count_rank_le_convolution 5 5).trans_eq (by decide +kernel)
  have ht1 := rank_profile_le_class_two_positive_quotient_of_bound 5 5 1 _ hQ1
  have ht2 := rank_profile_le_class_two_positive_quotient_of_bound 5 4 2 _ hQ2
  exact hcover.trans ((Nat.add_le_add (h0.trans (Nat.mul_le_mul_right _ hr0))
    (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hr1)) (Nat.add_le_add ht1 ht2))).trans_eq (by decide +kernel))

/-- A single generator rank contributes its binary characters and its order-three actions. -/
private theorem normal_sylow_at_rank_le (P : FiniteGrp.{0} → Prop) (r C : ℕ) (hr : r ≤ 12)
    (hR : ∀ G, P G → Group.rank G = r) (hC : gWith P 4096 ≤ C) :
    gWith (HasNormalThreeWithComplement P) 12288 +
      gWith (HasNormalSylowTwoKernel P) 12288 ≤ (2 ^ r + frattiniThreeWeight r) * C := by
  let B (d : ℕ) := if d = r then C else 0
  have hB (d : ℕ) : gWith (fun G => P G ∧ Group.rank G = d) 4096 ≤ B d := by
    by_cases he : d = r
    · subst d
      simpa only [B, ite_eq_left rfl] using
        (Higman.gWith_le_of_order_cover (P := fun G => P G ∧ Group.rank G = r) (fun _ _ h => h.1)).trans hC
    · have hempty : classesWith (fun G => P G ∧ Group.rank G = d) 4096 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, hg, hgr⟩, rfl⟩
        exact he (hgr.symm.trans (hR G hg))
      simp [B, he, gWith, hempty]
  have hN : gWith (HasNormalThreeWithComplement P) 12288 ≤
      ∑ d : Fin 13, 2 ^ d.val * B d := by
    apply (normal_three_two_power_classes_le_sum_rank_of_complements 12 _).trans
    apply sum_le_sum
    intro d _
    rw [show (fun G : FiniteGrp.{0} => Group.rank G = d.val ∧ P G) =
      (fun G => P G ∧ Group.rank G = d.val) from funext fun _ => propext and_comm]
    exact Nat.mul_le_mul_left _ (hB _)
  have hS := normal_sylow_two_kernel_le_rank_sum P 12 B (fun d _ => hB d)
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => 2 ^ d * B d) 13] at hN
  refine (Nat.add_le_add hN hS).trans_eq ?_
  simp [B, mul_ite, Finset.sum_ite_eq', Finset.mem_range, show r < 13 by omega, Nat.add_mul]

/-- The two normal Sylow families over noncentral rank-five binary groups of order 4096. -/
theorem order12288_normal_sylow_noncentral_rank_five_le :
    gWith (HasNormalThreeWithComplement Order4096NoncentralRankFive) 12288 +
      gWith (HasNormalSylowTwoKernel Order4096NoncentralRankFive) 12288 ≤ 124579176655159149541843647120539648 :=
  (normal_sylow_at_rank_le Order4096NoncentralRankFive 5 _ (by decide)
    (fun _ h => h.1) order4096_noncentral_rank_five_le).trans_eq (by decide +kernel)

/-- All rank-four binary kernels, including those with noncentral Frattini subgroup. -/
theorem order12288_normal_sylow_rank_four_le :
    gWith (HasNormalThreeWithComplement (fun P => Group.rank P = 4)) 12288 +
      gWith (HasNormalSylowTwoKernel (fun P => Group.rank P = 4)) 12288 ≤
        6892810042562790735273186331459584 :=
  (normal_sylow_at_rank_le (fun P => Group.rank P = 4) 4 _ (by decide)
    (fun _ h => h) order4096_rank_four_le_depth_histogram).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order12288_normal_sylow_noncentral_rank_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order12288_normal_sylow_noncentral_rank_five_le
