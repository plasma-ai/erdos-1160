module

public import Erdos1160.Order7560NineNormalizer
import Erdos1160.SharedSylowPrimeIndex
import Erdos1160.OrderOneHundredEightNormalKlein

public section
open Subgroup MulAction Finset
namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
theorem order7560_exists_index_thirty_five (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560) :
    ∃ H : Subgroup G, Nat.card H = 216 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hP (P : Sylow 3 G) : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 280) hG (by decide)).1
  obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 9) hP (by decide)
    (by rw [order7560_card_sylow_three G hG]; decide) (by decide +kernel)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = 9 := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by rw [index_eq_card_div, hU, hP]; decide +kernel
    exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
  have hm := card_sylow_modEq_one 3 H
  have hcP : Nat.card P' = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  have hmul := P'.card_mul_index
  rw [hcP] at hmul
  have hlow := Nat.le_of_dvd (Nat.pos_of_ne_zero P'.toSubgroup.index_ne_zero_of_finite) P'.card_dvd_index
  obtain ⟨h5,h7⟩ := order7560_order_nine_normalizer G hG R hR
  have hcard := (by decide +kernel : ∀ a ∈ (7560 : ℕ).divisors, 27 ∣ a → 108 ≤ a →
    ¬ 5 ∣ a → ¬ 7 ∣ a → a = 108 ∨ a = 216) _ (Nat.mem_divisors.mpr
    ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩) ⟨_,hmul.symm⟩ (by unfold Nat.ModEq at hm; omega) h5 h7
  rcases hcard with hc | hc
  · obtain ⟨K,hKn,hK,_⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three hc (by
      rintro ⟨J,hJ,hcJ⟩
      have hj := IsPGroup.of_card (p := 3) (n := 3) hcJ
      have he (T : Sylow 3 H) : J = T.toSubgroup := eq_of_le_of_card_ge (hj.le_sylow_of_normal T) (by
        rw [hcJ,show Nat.card T.toSubgroup = 27 from
          (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 4) hc (by decide)).1])
      exact hne (Sylow.subtype_injective (Sylow.ext ((he P').symm.trans (he Q')))))
    let D := K.map H.subtype
    have hD : Nat.card D = 4 := (Nat.card_congr (equivMapOfInjective _ _ H.subtype_injective).toEquiv).symm.trans hK
    let M := normalizer (D : Set G)
    have hDH : D ≤ H := fun a ⟨x,_,hx⟩ => hx ▸ x.property
    have hHM : H ≤ M := (normal_subgroupOf_iff_le_normalizer hDH).mp (by
      change ((K.map H.subtype).comap H.subtype).Normal
      rwa [comap_map_eq_self_of_injective H.subtype_injective])
    obtain ⟨T,hDT⟩ := (IsPGroup.of_card (p := 2) (n := 2) hD).exists_le_sylow
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 945) hG (by decide)).1
    have hidx : (D.subgroupOf T.toSubgroup).index = 2 := by
      rw [index_eq_card_div,Nat.card_congr (subgroupOfEquivOfLe hDT).toEquiv,hD,hT]; decide
    have hTM := (normal_subgroupOf_iff_le_normalizer hDT).mp (normal_of_index_eq_two hidx)
    have ht : M ≠ ⊤ := by
      intro he
      let : D.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hb | hb
      · rw [hb,card_bot] at hD; contradiction
      · rw [hb,card_top,hG] at hD; contradiction
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right
      (fun ht' => ht (top_le_iff.mp (ht' ▸ M.normalCore_le)))
    have hf := card_core_quotient_dvd_factorial M
    rw [← index_eq_card,hcore,index_bot,hG] at hf
    have hprod := M.card_mul_index.trans hG
    have hi : M.index = 7560 / Nat.card M := by rw [← hprod,Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hi] at hf
    refine ⟨M, (by decide +kernel : ∀ a ∈ (7560 : ℕ).divisors, 108 ∣ a → 8 ∣ a →
      7560 ∣ (7560/a).factorial → a = 216) _ (Nat.mem_divisors.mpr ⟨hG ▸ M.card_subgroup_dvd_card,by decide⟩)
      (hc ▸ card_dvd_of_le hHM) (by have hh := card_dvd_of_le hTM; rw [hT] at hh; exact hh) hf⟩
  · exact ⟨H,hc⟩

end Erdos1160.SeedThirteen
