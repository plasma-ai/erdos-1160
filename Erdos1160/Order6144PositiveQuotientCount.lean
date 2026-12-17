module

public import Erdos1160.Order6144FullParentCount
public import Erdos1160.RankClassTwoPositiveQuotient
import all Erdos1160.Order6144FullParentCount
import Erdos1160.Order1024RankFourBarCount
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup

namespace Erdos1160

theorem order2048_rank_five_noncentral_le_positive :
    order2048NoncentralRankCount 5 ≤ 1572844403221790757748736 := by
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
  have ht : gWith T 2048 ≤ 239275685648752411934720 :=
    (rank_profile_le_class_two_positive_quotient 5 4 1).trans_eq (by decide +kernel)
  exact hcover.trans ((Nat.add_le_add (h0.trans (Nat.mul_le_mul_right _ hr0))
    (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hr1)) ht)).trans_eq (by decide +kernel))

/-- The index-two parent count and third-layer quotient count cover the last
noncentral Frattini stratum of order 2048. -/
theorem order6144_positive_quotient_count_le : g 6144 ≤ 4263386873357627781567602688 := by
  have h := order6144_count_le_single_middle_rank
  have h5 := order2048_rank_five_noncentral_le_positive
  omega

end Erdos1160
