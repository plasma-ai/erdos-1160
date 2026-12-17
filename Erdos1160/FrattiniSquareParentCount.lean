module

public import Erdos1160.FrattiniIndexTwoExtensionCount
public import Erdos1160.FrattiniSquareParent
public import Erdos1160.RestrictedKernelCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- When the Frattini subgroup is smaller than the Frattini quotient, bound
a rank stratum by the preceding rank in groups of half the order. -/
theorem rank_class_count_le_index_two_parent
    (d t : ℕ) (ht : t < d + 1) :
    gWith (fun E => Group.rank E = d + 1) (2 ^ (d + t + 1)) ≤
      gWith (fun E => Group.rank E = d) (2 ^ (d + t)) * (2 ^ t) ^ (d + 1) := by
  let P (L E : FiniteGrp.{0}) := HasFrattiniIndexTwoKernel L E
  apply le_trans ?_ (gWith_by_restricted_kernel_le (fun E => Group.rank E = d) P
    (2 ^ (d + t)) (2 ^ (d + t + 1)) ((2 ^ t) ^ (d + 1)) ?_ ?_)
  · apply Higman.gWith_le_of_order_cover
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
    exact ⟨FiniteGrp.of H, hH, hrH, H, hi, hm, ⟨MulEquiv.refl H⟩⟩
  · rintro L L' E e ⟨H, hi, hm, ⟨u⟩⟩
    exact ⟨H, hi, hm, ⟨e.trans u⟩⟩
  · intro L hL hr
    have hΦ := (card_frattini_of_two_pow_card hL).2
    rw [hr, Nat.add_sub_cancel_left] at hΦ
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) hL)
    rw [hL, hr, hΦ, mul_comm 2, ← pow_succ] at h
    exact h

end Erdos1160
