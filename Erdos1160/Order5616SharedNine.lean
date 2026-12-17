module

public import Erdos1160.SharedSylowPrimeIndex
import all Erdos1160.Order2160SharedNine
import Erdos1160.OrderOneHundredEightNormalKlein
import Erdos1160.OrderOneHundredEightSylow

/-! # Compressing the 52 Sylow three-subgroups at order 5616 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order5616

private theorem normalizer_proper {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (R : Subgroup G) (hr : 1 < Nat.card R)
    (hlt : Nat.card R < 5616) : normalizer (R : Set G) ≠ ⊤ := by
  intro ht
  let : R.Normal := normalizer_eq_top_iff.mp ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with hh | hh
  · rw [hh, card_bot] at hr; omega
  · rw [hh, card_top, hG] at hlt; omega

private theorem larger_subgroup {G : Type} [Group G] [Finite G] {H T : Subgroup G}
    (hG : Nat.card G = 5616) (hH : Nat.card H = 108) (hlt : H < T) (hT : T ≠ ⊤) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index ≤ 26 := by
  have hd := Subgroup.card_dvd_of_le hlt.le
  have hgt := Subgroup.card_lt_of_lt hlt
  rw [hH] at hd hgt
  obtain ⟨k, hk⟩ := hd
  have hlow : 216 ≤ Nat.card T := by omega
  have hvol := (Nat.mul_le_mul_right T.index hlow).trans_eq (T.card_mul_index.trans hG)
  exact ⟨T, hT, by omega⟩

private theorem compress {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hs : Nat.card (Sylow 3 G) = 52)
    (H : Subgroup G) (h108 : Nat.card H = 108) (htr : Nontrivial (Sylow 3 H)) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index ≤ 26 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let U : Sylow 3 H := default
  have hu : Nat.card U = 27 := (sylow_card_index_of_card_eq_prime_pow_mul U
    (a := 3) (k := 4) h108 (by decide)).1
  let P := (U : Subgroup H).map H.subtype
  have hP : Nat.card P = 27 := (Subgroup.card_map_of_injective H.subtype_injective).trans hu
  let Q : Sylow 3 G := Sylow.ofCard P (by rw [hP, hG]; decide +kernel)
  let N := normalizer (P : Set G)
  have hnidx : N.index = 52 := Q.card_eq_index_normalizer.symm.trans hs
  have hN := N.card_mul_index
  rw [hnidx, hG] at hN
  have hN108 : Nat.card N = 108 := by omega
  have hNo (A : Subgroup H) (hAn : A.Normal) (ha : Nat.card A = 27) : False := by
    let T : Sylow 3 H := Sylow.ofCard A (by rw [ha, h108]; decide +kernel)
    let : T.toSubgroup.Normal := hAn
    have htop : normalizer (T : Set H) = ⊤ := T.toSubgroup.normalizer_eq_top
    have he := T.card_eq_index_normalizer
    rw [htop, index_top] at he
    exact (by have h := Finite.one_lt_card (α := Sylow 3 H); omega)
  obtain ⟨h4, f, _, hker, hku⟩ := order_one_hundred_eight_of_nonnormal_three h108 U (fun hn => hNo _ hn hu)
  let R := f.ker.map H.subtype
  have hR : Nat.card R = 9 := (Subgroup.card_map_of_injective H.subtype_injective).trans hker
  have hrP : R ≤ P := Subgroup.map_mono hku
  have hHR : H ≤ normalizer (R : Set G) := by
    simpa only [f.ker.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using
      (Subgroup.le_normalizer_map (H := f.ker) H.subtype)
  by_cases hneR : H ≠ normalizer (R : Set G)
  · exact larger_subgroup hG h108 (lt_of_le_of_ne hHR hneR) (normalizer_proper hG R (by omega) (by omega))
  have he : H = normalizer (R : Set G) := not_not.mp hneR
  obtain ⟨t, hto⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN108]; decide)
  let x : G := t
  have hxN : x ∈ N := t.property
  have hx2 : x ^ 2 = 1 := (Subgroup.orderOf_coe t).trans hto ▸ pow_orderOf_eq_one x
  have hnx : x ∉ H := by
    intro hx
    let y : H := ⟨x, hx⟩
    have hy : y ∈ normalizer ((U : Subgroup H) : Set H) := by
      have hsub : P.subgroupOf H = U := by
        change ((U : Subgroup H).map H.subtype).comap H.subtype = _
        ext z
        constructor
        · rintro ⟨w, hw, hz⟩
          exact (H.subtype_injective hz) ▸ hw
        · exact fun hz => ⟨z, hz, rfl⟩
      rw [← hsub, ← Subgroup.subgroupOf_normalizer_eq (Subgroup.map_subtype_le _)]
      exact hxN
    let y' : normalizer ((U : Subgroup H) : Set H) := ⟨y, hy⟩
    have hn := (normalizer ((U : Subgroup H) : Set H)).card_mul_index
    have hindex : (normalizer ((U : Subgroup H) : Set H)).index = 4 :=
      U.card_eq_index_normalizer.symm.trans h4
    rw [hindex, h108] at hn
    have htwo : orderOf y' = 2 := (Subgroup.orderOf_coe y').symm.trans
      ((Subgroup.orderOf_coe y).symm.trans ((Subgroup.orderOf_coe t).trans hto))
    have hdiv := orderOf_dvd_natCard y'
    rw [htwo, show Nat.card (normalizer ((U : Subgroup H) : Set H)) = 27 by omega] at hdiv
    norm_num at hdiv
  let a := (MulAut.conj x).toMonoidHom
  let S := R.map a
  have hS : Nat.card S = 9 := (Subgroup.card_map_of_injective (MulAut.conj x).injective).trans hR
  have haP : P.map a = P := Subgroup.mem_normalizer_iff_map_conj_eq.mp hxN
  have hsP : S ≤ P := (Subgroup.map_mono hrP).trans_eq haP
  have hne : R ≠ S := fun hh => hnx (he.symm ▸ Subgroup.mem_normalizer_iff_map_conj_eq.mpr hh.symm)
  obtain ⟨hD, hPD⟩ := order2160_shared_lines P R S hP hR hS hrP hsP hne
  let D := R ⊓ S
  have hxD : x ∈ normalizer (D : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    have hSmap : S.map a = R := by
      change (R.map a).map a = R
      rw [Subgroup.map_map]
      have haa : a.comp a = MonoidHom.id G := by
        ext g
        change x * (x * g * x⁻¹) * x⁻¹ = g
        have hxx : x * x = 1 := by simpa only [pow_two] using hx2
        calc
          x * (x * g * x⁻¹) * x⁻¹ = (x * x) * g * (x * x)⁻¹ := by group
          _ = g := by simp [hxx]
      rw [haa, Subgroup.map_id]
    change (R ⊓ S).map a = R ⊓ S
    rw [Subgroup.map_inf _ _ _ (MulAut.conj x).injective, hSmap]
    exact inf_comm S R
  obtain ⟨V, hVn, hV, _⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three h108
    (fun ⟨A, hn, ha⟩ => hNo A hn ha)
  let : V.Normal := hVn
  let W := V.map H.subtype
  have hW : Nat.card W = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hV
  have hwR := order2160_four_centralizes_nine H V f.ker hV hker
  have hWD : W ≤ centralizer (D : Set G) := hwR.trans (Subgroup.centralizer_le (show (D : Set G) ⊆ R from inf_le_left))
  have hjoin : W ⊔ P = H := by
    have hle : W ⊔ P ≤ H := sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
    have h₄ : 4 ∣ Nat.card ↥(W ⊔ P) := hW ▸ Subgroup.card_dvd_of_le (le_sup_left : W ≤ W ⊔ P)
    have h₂₇ : 27 ∣ Nat.card ↥(W ⊔ P) := hP ▸ Subgroup.card_dvd_of_le (le_sup_right : P ≤ W ⊔ P)
    have h108' : 108 ∣ Nat.card ↥(W ⊔ P) := Nat.lcm_dvd h₄ h₂₇
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [h108]; exact Nat.le_of_dvd Nat.card_pos h108')
  have hHN : H ≤ normalizer (D : Set G) :=
    hjoin ▸ (sup_le hWD hPD).trans (Subgroup.centralizer_le_normalizer _)
  have hlt : H < normalizer (D : Set G) := lt_of_le_of_ne hHN (fun hh => hnx (hh.symm ▸ hxD))
  change Nat.card D = 3 at hD
  exact larger_subgroup hG h108 hlt (normalizer_proper hG D (by omega) (by omega))

theorem subgroup_index_le_twenty_six_of_fifty_two {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hs : Nat.card (Sylow 3 G) = 52) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index ≤ 26 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp (P : Sylow 3 G) : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 208) hG (by decide)).1
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count (v := 9) hp (by decide)
    (by rw [hs]; decide) (by decide +kernel)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = 9 := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [Subgroup.index_eq_card_div, hU, hp T]; decide +kernel
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp (Subgroup.normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hpc : Nat.card P' = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hp P)
  have hlo := Finite.one_lt_card (α := Sylow 3 H)
  have hmod := card_sylow_modEq_one 3 H
  have hd := P'.card_dvd_index
  have hvol := P'.card_mul_index
  rw [hpc] at hvol
  have hl : 4 ≤ Nat.card (Sylow 3 H) := by
    by_contra! h
    interval_cases hval : Nat.card (Sylow 3 H) <;> simp_all +decide
  have hi := hl.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero P'.toSubgroup.index_ne_zero_of_finite) hd)
  have hgt : 108 ≤ Nat.card H := by omega
  by_cases he : Nat.card H = 108
  · exact compress hG hs H he inferInstance
  have hdiv := H.card_subgroup_dvd_card
  rw [hG] at hdiv
  have test : ∀ a ∈ (5616 : ℕ).divisors, 108 < a → 27 ∣ a → 216 ≤ a := by decide +kernel
  have h216 := test _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (by omega) (hp P ▸ Subgroup.card_dvd_of_le hPH)
  change Nat.card R = 9 at hR
  have hh := (Nat.mul_le_mul_right H.index h216).trans_eq (H.card_mul_index.trans hG)
  exact ⟨H, normalizer_proper hG R (by omega) (by omega), by omega⟩

end Erdos1160.Order5616
