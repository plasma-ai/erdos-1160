module

public import Erdos1160.Order6144NormalParentCount
public import Erdos1160.FrattiniNoncentralIndexTwoCount
import Erdos1160.Order1024ClassBound
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem rank_six_index_two_parent (E : FiniteGrp.{0}) (hE : Nat.card E = 2048)
    (hr : Group.rank E = 6) :
    ∃ L : FiniteGrp.{0}, Nat.card L = 1024 ∧ Group.rank L = 5 ∧ HasFrattiniIndexTwoKernel L E := by
  have hΦ : Nat.card (frattini E) = 32 := by
    rw [(card_frattini_of_two_pow_card (n := 11) hE).2, hr]; decide
  obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini (IsPGroup.of_card (p := 2) (n := 11) hE)
    5 hΦ (by omega)
  have hH : Nat.card H = 1024 := by
    have h := H.card_mul_index
    rw [hi, hE] at h
    omega
  have hf : Nat.card (frattini H) = 32 :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ hΦ)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 10) hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2)
    (show 2 ^ (10 - Group.rank H) = 2 ^ 5 from he.symm.trans hf)
  exact ⟨FiniteGrp.of H, hH, by change Group.rank H = 5; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩

private theorem rank_five_parent_fiber (L : FiniteGrp.{0}) (hL : Nat.card L = 1024)
    (hr : Group.rank L = 5) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ 2 ^ 23 := by
  have hΦ : Nat.card (frattini L) = 32 := by
    rw [(card_frattini_of_two_pow_card (n := 10) hL).2, hr]; decide
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  have hsm : Nat.card C ≤ 16 := by
    have h := card_lt_of_lt hlt
    obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
    have hh : 2 ≤ m := by
      by_contra! h'
      interval_cases m <;> simp_all
    have hle := Nat.mul_le_mul_left (Nat.card C) hh
    omega
  have h := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (p := 2) (n := 10) hL) hn
  have hb : Nat.card (frattini L ⊓ center L : Subgroup L) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left hsm _
  rw [hL, hr, hΦ, show 2 * 1024 = 2048 by decide] at h
  omega

/-- Splitting the parents by centrality of their Frattini subgroups bounds the
entire rank-six stratum at order 2048. -/
theorem order2048_rank_six_center_weighted_le :
    gWith (fun P => Group.rank P = 6) 2048 ≤ 17536920196895687388954624 := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = 5 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let P (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 1024 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![P false, P true]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 2048) (P := fun E => Group.rank E = 6) (by
    intro E hE hr
    obtain ⟨L, hL, hrL, h⟩ := rank_six_index_two_parent E hE hr
    by_cases hc : frattini L ≤ center L
    · exact ⟨1, L, hL, ⟨hrL, hc⟩, h⟩
    · exact ⟨0, L, hL, ⟨hrL, hc⟩, h⟩)
  rw [Fin.sum_univ_two] at hcover
  have hsum (b : Bool) (c : ℕ) (hc : ∀ L : FiniteGrp.{0}, Nat.card L = 1024 → R b L →
      gWith (HasFrattiniIndexTwoKernel L) 2048 ≤ c) :
      gWith (P b) 2048 ≤ gWith (R b) 1024 * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) 1024 2048 c _ hc
    rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  have h0 := hsum false (2 ^ 23) (fun L hL hr => rank_five_parent_fiber L hL hr.1 hr.2)
  have h1 := hsum true (2 ^ 30) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) (n := 10) hL)
    rw [hL, (card_frattini_of_two_pow_card (n := 10) hL).2, hr.1] at h
    exact h)
  have hr0 : gWith (R false) 1024 ≤ 2 ^ 60 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1024)).trans
      order1024_classes_le_two_pow60
  have hr1 : gWith (R true) 1024 ≤ 7325330413858084 :=
    (central_frattini_rank_classes_le 10 5 (by decide)).trans_eq (by decide +kernel)
  exact hcover.trans ((Nat.add_le_add (h0.trans (Nat.mul_le_mul_right _ hr0))
    (h1.trans (Nat.mul_le_mul_right _ hr1))).trans_eq (by decide +kernel))

/-- Only the rank-five noncentral Frattini group count remains at order 6144. -/
theorem order6144_count_le_single_middle_rank :
    g 6144 ≤ 4205191630438421523530899456 + 37 * order2048NoncentralRankCount 5 := by
  have h := order6144_count_le_two_middle_ranks
  have h6 : order2048NoncentralRankCount 6 ≤ 17536920196895687388954624 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans order2048_rank_six_center_weighted_le
  omega

end Erdos1160
