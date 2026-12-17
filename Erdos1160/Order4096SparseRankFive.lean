module

public import Erdos1160.Order12288NormalSylowRankCount
import Erdos1160.ClassTwoKernelConvolutionCount
import Erdos1160.RankClassTwoPositiveQuotient
import all Erdos1160.Order12288NormalSylowRankCount
import Erdos1160.RankFourChildDepthHistogram

public import Erdos1160.SparseSquareQuotientDescendants
public import Erdos1160.Order12288NormalSylowRankFive
import all Erdos1160.Order12288NormalSylowRankFive

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

theorem order4096_noncentral_rank_five_sparse_le :
    gWith Order4096NoncentralRankFive 4096 ≤ 491613998217146685734714255343616 := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = 4 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let P (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 2048 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let T (s : ℕ) (E : FiniteGrp.{0}) := Group.rank E = 5 ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup E))) = 2 ^ s
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![P false, P true, T 1, fun G => T 2 G ∧ NoSameFrattiniParent G]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 4096)
    (P := Order4096NoncentralRankFive) (by
      rintro E hE ⟨hr, hn⟩
      by_cases hv : ∃ L : FiniteGrp.{0}, Nat.card L = 2048 ∧ Group.rank L = 4 ∧ HasFrattiniIndexTwoKernel L E
      · obtain ⟨L, hL, hrL, h⟩ := hv
        by_cases hc : frattini L ≤ center L
        · exact ⟨1, L, hL, ⟨hrL, hc⟩, h⟩
        · exact ⟨0, L, hL, ⟨hrL, hc⟩, h⟩
      obtain ht | ht := (rank_five_parent_or_small_third_layer E hE hr hn).resolve_left hv
      · exact ⟨2, hr, ht⟩
      · refine ⟨3, ⟨hr, ht⟩, ?_⟩
        intro H hi hm
        have hH : Nat.card H = 2048 := by
          have h := H.card_mul_index
          rw [hi,hE] at h
          omega
        have hf : Nat.card (frattini H) = 2 ^ (12 - Group.rank E) :=
          (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
            (hm ▸ (card_frattini_of_two_pow_card (n := 12) hE).2)
        obtain ⟨hle, hΦ⟩ := card_frattini_of_two_pow_card (n := 11) hH
        have hsub := Nat.pow_right_injective (by decide : 1 < 2) (hΦ.symm.trans hf)
        exact hv ⟨FiniteGrp.of H, hH, by change Group.rank H = 4; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩)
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
  have ht1 := rank_profile_le_class_two_positive_quotient_of_bound 5 5 1 _ hQ1
  have ht2 : gWith (fun G => T 2 G ∧ NoSameFrattiniParent G) 4096 ≤ 2 ^ 95 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩)).trans (rank_five_sparse_descendants_le 2)
  exact hcover.trans ((Nat.add_le_add (h0.trans (Nat.mul_le_mul_right _ hr0))
    (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hr1)) (Nat.add_le_add ht1 ht2))).trans_eq (by decide +kernel))

/-- Sum the central and noncentral rank-five order-4096 counts. -/
theorem order4096_rank_five_sparse_le :
    gWith (fun G => Group.rank G = 5) 4096 ≤ 491614007888627034579837567729608 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => Group.rank G = 5 ∧ frattini G ≤ center G, Order4096NoncentralRankFive]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 4096) (P := fun G => Group.rank G = 5) (by
    intro G _ hr
    by_cases hc : frattini G ≤ center G
    · exact ⟨0, hr, hc⟩
    · exact ⟨1, hr, hc⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add (central_frattini_rank_classes_le 12 5 (by decide))
    order4096_noncentral_rank_five_sparse_le).trans_eq (by decide +kernel))

end Erdos1160
