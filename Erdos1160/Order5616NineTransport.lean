module

public import Erdos1160.Order5616SharedNine
import all Erdos1160.Order2160SharedNine
import Erdos1160.OrderOneHundredEightNormalKlein

/-! # Pointwise fusion across a shared subgroup of order nine -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order5616

def SmallIndex (G : Type) [Group G] : Prop := ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 26

local instance order5616TransportPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem transport_across_nine {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hno : ¬ SmallIndex G)
    (R : Subgroup G) (hR : Nat.card R = 9) (P Q : Sylow 3 G) (hp : R ≤ P) (hq : R ≤ Q) :
    ∃ c ∈ centralizer (R : Set G), c • P = Q := by
  classical
  by_cases hne : P = Q
  · exact ⟨1, one_mem _, (one_smul _ _).trans hne⟩
  let H := normalizer (R : Set G)
  have hcard (T : Sylow 3 G) : Nat.card T = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 208) hG (by decide)).1
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = 9 := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hi : U.index = (Nat.card T).minFac := by rw [index_eq_card_div, hU, hcard]; decide +kernel
    exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hi)
  have hPH := hle P hp
  have hQH := hle Q hq
  let U := P.subtype hPH
  let W := Q.subtype hQH
  have htr : Nontrivial (Sylow 3 H) := ⟨⟨U, W, fun h => hne (Sylow.subtype_injective h)⟩⟩
  have huc : Nat.card U = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hcard P)
  have hlo := Finite.one_lt_card (α := Sylow 3 H)
  have hmod := card_sylow_modEq_one 3 H
  have hl : 4 ≤ Nat.card (Sylow 3 H) := by
    by_contra! h
    interval_cases hv : Nat.card (Sylow 3 H) <;> simp_all +decide
  have hidx := hl.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero U.toSubgroup.index_ne_zero_of_finite) U.card_dvd_index)
  have hprod := U.card_mul_index
  rw [huc] at hprod
  have ht : H ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
    · rw [h, card_bot] at hR; omega
    · rw [h, card_top, hG] at hR; omega
  have h108 : Nat.card H = 108 := by
    by_contra hn
    have hdiv := H.card_subgroup_dvd_card
    rw [hG] at hdiv
    have test : ∀ a ∈ (5616 : ℕ).divisors, 108 < a → 27 ∣ a → 216 ≤ a := by decide +kernel
    have h216 := test _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (by omega) (huc ▸ U.toSubgroup.card_subgroup_dvd_card)
    have h := (Nat.mul_le_mul_right H.index h216).trans_eq (H.card_mul_index.trans hG)
    exact hno ⟨H, ht, by omega⟩
  have hnon : ¬ ∃ A : Subgroup H, A.Normal ∧ Nat.card A = 27 := by
    rintro ⟨A, hA, ha⟩
    let T : Sylow 3 H := Sylow.ofCard A (by rw [ha, h108]; decide +kernel)
    let : T.toSubgroup.Normal := hA
    have he := T.card_eq_index_normalizer
    have htop : normalizer (T : Set H) = ⊤ := T.toSubgroup.normalizer_eq_top
    rw [htop, index_top] at he
    omega
  obtain ⟨V, hVn, hv, _⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three h108 hnon
  let : V.Normal := hVn
  let D := R.subgroupOf H
  let : D.Normal := R.normal_in_normalizer
  have hd : Nat.card D = 9 := (Nat.card_congr (subgroupOfEquivOfLe R.le_normalizer).toEquiv).trans hR
  have hVC := order2160_four_centralizes_nine H V D hv hd
  have hDR : D.map H.subtype = R := Subgroup.map_subgroupOf_eq_of_le R.le_normalizer
  rw [hDR] at hVC
  have htop : V ⊔ U.toSubgroup = ⊤ := by
    have hd4 : 4 ∣ Nat.card (V ⊔ U.toSubgroup : Subgroup H) := hv ▸ Subgroup.card_dvd_of_le le_sup_left
    have hd27 : 27 ∣ Nat.card (V ⊔ U.toSubgroup : Subgroup H) := huc ▸ Subgroup.card_dvd_of_le le_sup_right
    have hall : 108 ∣ Nat.card (V ⊔ U.toSubgroup : Subgroup H) := Nat.lcm_dvd hd4 hd27
    exact eq_of_le_of_card_ge le_top (by rw [card_top, h108]; exact Nat.le_of_dvd Nat.card_pos hall)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq H U W
  obtain ⟨c, hc, p, hp', rfl⟩ := mem_sup_of_normal_left.mp (htop ▸ mem_top a : a ∈ V ⊔ U.toSubgroup)
  have he : p • U = U := Sylow.smul_eq_iff_mem_normalizer.mpr (U.le_normalizer hp')
  rw [mul_smul, he] at ha
  refine ⟨c, hVC ⟨c, hc, rfl⟩, ?_⟩
  apply Sylow.subtype_injective
  simpa only [U, W, Sylow.smul_subtype, Subgroup.smul_def] using ha

end Erdos1160.Order5616
