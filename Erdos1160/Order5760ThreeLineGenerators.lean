module

public import Erdos1160.Order5760ThreeCycles
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Subgroup

namespace Erdos1160

theorem order5760_three_line_generators {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5760) (L T H : Subgroup G) (hL : Nat.card L = 3) (hT : Nat.card T = 8)
    (hH : Nat.card H = 360) (hLH : L ≤ H) (hTH : T ≤ H) (z : G) (hz : orderOf z = 5) (hzH : z ∈ H) :
    ∃ x ∈ H, ∃ y : G, orderOf y = 5 ∧
      (((L ⊔ T) ⊔ zpowers z) ⊔ zpowers x) ⊔ zpowers y = ⊤ := by
  let K := (L ⊔ T) ⊔ zpowers z
  have hKH : K ≤ H := sup_le (sup_le hLH hTH) (zpowers_le.mpr hzH)
  have h3 : 3 ∣ Nat.card K := hL ▸ card_dvd_of_le ((show L ≤ L ⊔ T from le_sup_left).trans le_sup_left)
  have h8 : 8 ∣ Nat.card K := hT ▸ card_dvd_of_le ((show T ≤ L ⊔ T from le_sup_right).trans le_sup_left)
  have h5 : 5 ∣ Nat.card K := ((Nat.card_zpowers z).trans hz) ▸ card_dvd_of_le (show zpowers z ≤ K from le_sup_right)
  have h120 : 120 ∣ Nat.card K := Nat.lcm_dvd (Nat.lcm_dvd h3 h8) h5
  obtain ⟨x, hx, hK⟩ : ∃ x ∈ H, K ⊔ zpowers x = H := by
    by_cases he : K = H
    · exact ⟨1, H.one_mem, by simp [he]⟩
    obtain ⟨x, hx, hxK⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hKH he)
    let J := K ⊔ zpowers x
    have hKJ : K < J := lt_of_le_of_ne le_sup_left (fun he =>
      hxK (he ▸ (show x ∈ J from (show zpowers x ≤ J from le_sup_right) (mem_zpowers x))))
    have hJH : J ≤ H := sup_le hKH (zpowers_le.mpr hx)
    have hlow := card_lt_of_lt hKJ
    have hj : Nat.card J ∣ 360 := hH ▸ card_dvd_of_le hJH
    have hstep : 120 ∣ Nat.card J := h120.trans (card_dvd_of_le hKJ.le)
    have hmin := Nat.le_of_dvd (Nat.card_pos (α := K)) h120
    have ht : ∀ j : Fin 361, j.val ∣ 360 → 120 ∣ j.val → 120 < j.val → j.val = 360 := by decide +kernel
    have hcard := ht ⟨Nat.card J, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hj)⟩ hj hstep ((lt_of_le_of_lt hmin hlow))
    exact ⟨x, hx, eq_of_le_of_card_ge hJH (hH.trans hcard.symm).le⟩
  have hproper : H ≠ ⊤ := fun he => by rw [he, card_top, hG] at hH; contradiction
  obtain ⟨y, hy, hyH⟩ := prime_order_outside Nat.prime_five z hz H hproper
  refine ⟨x, hx, y, hy, ?_⟩
  change (K ⊔ zpowers x) ⊔ zpowers y = ⊤
  rw [hK]
  let J := H ⊔ zpowers y
  have hlow := card_mul_prime_le_of_adjoin Nat.prime_five (show H ≤ J from le_sup_left) hy hyH
    ((show zpowers y ≤ J from le_sup_right) (mem_zpowers y))
  rw [hH] at hlow
  by_contra hn
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore).resolve_right
    (fun he => hn (top_le_iff.mp (he ▸ J.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial J
  rw [← Subgroup.index_eq_card, hc, Subgroup.index_bot, hG] at hf
  have hh := J.card_mul_index
  rw [hG] at hh
  have hi : J.index ≤ 3 := by
    have := Nat.mul_le_mul_right J.index hlow
    rw [hh] at this
    omega
  exact (by decide : ¬ 5760 ∣ Nat.factorial 3) (hf.trans (Nat.factorial_dvd_factorial hi))

end Erdos1160
