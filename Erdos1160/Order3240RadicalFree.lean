module

public import Erdos1160.Order3240SharedTwentySeven
import all Erdos1160.Order1620RadicalFree
import all Erdos1160.Order1680RadicalFree

/-! # A nontrivial solvable radical at order 3240 -/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]

private theorem order3240_no_small_index (hG : Nat.card G = 3240)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) (hi : H.index = 2 ∨ H.index = 4 ∨ H.index = 5 ∨ H.index = 8) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have he := H.card_mul_index
  rw [hG] at he
  rcases hi with h2 | hi
  · let : H.Normal := H.normal_of_index_eq_two h2
    rw [h2] at he
    have hc : Nat.card H = 1620 := by omega
    exact not_order1620_radical_free hc
      (order1680_no_solvable_normal_subgroup (order1680_normal_solvableRadical_eq_bot hrad H))
  · have hd := card_dvd_of_le H.normalCore_le
    have hs : Group.IsSolvable H.normalCore := by
      rcases hi with h | h | h <;> rw [h] at he
      · exact solvable_of_card_dvd_810 ((show Nat.card H = 810 by omega) ▸ hd)
      · have hH : Nat.card H = 648 := by omega
        rw [hH] at hd
        exact solvable_of_card_dvd_prime_powers 2 3 3 4 hd
      · exact solvable_of_card_dvd_810 (((show Nat.card H = 405 by omega) ▸ hd).trans
          (by decide : 405 ∣ 810))
    have hb := hrad H.normalCore inferInstance hs
    have hf := card_core_quotient_dvd_factorial H
    rw [← H.normalCore.index_eq_card, hb, Subgroup.index_bot, hG] at hf
    rcases hi with h | h | h
    · exact (by decide : ¬ 3240 ∣ Nat.factorial 4) (h ▸ hf)
    · exact (by decide : ¬ 3240 ∣ Nat.factorial 5) (h ▸ hf)
    · exact (by decide : ¬ 3240 ∣ Nat.factorial 8) (h ▸ hf)

private theorem order3240_no_index_ten (hG : Nat.card G = 3240)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) (hi : H.index = 10) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have he := H.card_mul_index
  rw [hi, hG] at he
  have hH : Nat.card H = 324 := by omega
  have hd : Nat.card H.normalCore ∣ 324 := hH ▸ card_dvd_of_le H.normalCore_le
  have hb := hrad H.normalCore inferInstance (solvable_of_card_dvd_prime_powers 2 3 2 4 hd)
  have hmax : IsCoatom H := by
    refine ⟨fun h => by rw [h, index_top] at hi; omega, fun K hHK => ?_⟩
    have hd10 : K.index ∣ 10 := hi ▸ index_dvd_of_le hHK.le
    have hn : K.index ≠ 10 := by
      intro h
      have hk := K.card_mul_index
      rw [h, hG] at hk
      have hl := Subgroup.card_lt_of_lt hHK
      omega
    have test : ∀ d ∈ (10 : ℕ).divisors, d ≠ 10 → d = 1 ∨ d = 2 ∨ d = 5 := by decide
    rcases test _ (Nat.mem_divisors.mpr ⟨hd10, by decide⟩) hn with h | h | h
    · exact index_eq_one.mp h
    · exact (order3240_no_small_index hG hrad K (Or.inl h)).elim
    · exact (order3240_no_small_index hG hrad K (Or.inr (Or.inr (Or.inl h)))).elim
  let X := G ⧸ H
  let f := MulAction.toPermHom G X
  have hX : Nat.card X = 10 := H.index_eq_card.symm.trans hi
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hb)
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hX]; decide)
  let : Fintype X := Fintype.ofFinite _
  have hF : Fintype.card X = 10 := Nat.card_eq_fintype_card.symm.trans hX
  let : IsPreprimitive G X := (isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ H)).mp
    ((stabilizer_quotient H).symm ▸ hmax)
  let map : X →ₑ[f.rangeRestrict] X := ⟨id, fun _ _ => rfl⟩
  have hprim : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := map) Function.surjective_id
  let P : Sylow 3 G := default
  let R := P.toSubgroup.map f
  have hR : Nat.card R = 3 ^ 4 := (card_map_of_injective hf).trans
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 40) hG (by decide)).1
  have hfull : Nat.card R = 3 ^ (Nat.card (Perm X)).factorization 3 := by
    rw [hR, Nat.card_perm, hX]
    decide +kernel
  have hA := alternatingGroup_le_of_isPreprimitive_of_sylow_three_le (by omega : 3 ≤ Fintype.card X)
    f.range hprim (Sylow.ofCard R hfull) (Subgroup.map_le_range _ _)
  have hAut : Nat.card (alternatingGroup X) = 1814400 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, hF]
    decide
  have hr := card_ker_mul_card_range f
  rw [(MonoidHom.ker_eq_bot_iff f).mpr hf, Subgroup.card_bot, one_mul, hG] at hr
  have hle := Subgroup.card_le_of_le hA
  rw [hAut, hr] at hle
  omega

/-- Every group of order 3240 has a nontrivial solvable normal subgroup. -/
theorem not_order3240_radical_free (hG : Nat.card G = 3240)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP (T : Sylow 3 G) : Nat.card T = 81 ∧ T.index = 40 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 40) hG (by decide)
  let P : Sylow 3 G := default
  have hd : Nat.card (Sylow 3 G) ∣ 40 := (hP P).2 ▸ P.card_dvd_index
  have test : ∀ d ∈ (40 : ℕ).divisors, d ≡ 1 [MOD 3] →
      d = 1 ∨ d = 4 ∨ d = 10 ∨ d = 40 := by decide
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 3 G) with h | h | h | h
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hb := hrad P.toSubgroup P.normal_of_subsingleton inferInstance
    have hc : Nat.card P.toSubgroup = 81 := (hP P).1
    rw [hb, Subgroup.card_bot] at hc
    omega
  · exact order3240_no_small_index hG hrad _ (Or.inr (Or.inl (P.card_eq_index_normalizer.symm.trans h)))
  · exact order3240_no_index_ten hG hrad _ (P.card_eq_index_normalizer.symm.trans h)
  · obtain ⟨U, V, hUV, hR⟩ := order3240_shared_twenty_seven_of_forty_sylow_three (fun T => (hP T).1) h
    let R := U.toSubgroup ⊓ V.toSubgroup
    let N := normalizer (R : Set G)
    have hle (T : Sylow 3 G) (hRT : R ≤ T.toSubgroup) : T.toSubgroup ≤ N := by
      let W := R.subgroupOf T.toSubgroup
      have hW : Nat.card W = 27 := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
      have he := W.card_mul_index
      rw [hW, (hP T).1] at he
      have hidx : W.index = (Nat.card T).minFac := by
        rw [(hP T).1, show Nat.minFac 81 = 3 by decide +kernel]
        omega
      exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hidx)
    have hUN := hle U inf_le_left
    have hVN := hle V inf_le_right
    let U' := U.subtype hUN
    let V' := V.subtype hVN
    let : Nontrivial (Sylow 3 N) := ⟨⟨U', V', fun he => hUV (Sylow.subtype_injective he)⟩⟩
    have hn : 1 < Nat.card (Sylow 3 N) := Finite.one_lt_card
    have hU' : Nat.card U' = 81 := (Nat.card_congr (subgroupOfEquivOfLe hUN).toEquiv).trans (hP U).1
    have he := U'.card_mul_index
    rw [hU'] at he
    have hprod : 81 * (U'.index * N.index) = 3240 := by
      rw [← Nat.mul_assoc, he, N.card_mul_index, hG]
    have h40 : U'.index * N.index = 40 := by omega
    have hdN : N.index ∣ 40 := h40 ▸ dvd_mul_left _ _
    have hpos := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
    have hidx : U'.index = 40 / N.index := by rw [← h40, Nat.mul_div_cancel _ hpos]
    have hne : N.index ≠ 1 := by
      intro hi
      have htop : normalizer (R : Set G) = ⊤ := index_eq_one.mp hi
      let : R.Normal := normalizer_eq_top_iff.mp htop
      let : Group.IsNilpotent R := (IsPGroup.of_card (p := 3) (n := 3) hR).isNilpotent
      have hb := hrad R inferInstance inferInstance
      have hcard : Nat.card R = 27 := hR
      rw [hb, Subgroup.card_bot] at hcard
      omega
    have hcount := card_sylow_modEq_one 3 N
    have hfour : 4 ≤ Nat.card (Sylow 3 N) := by change Nat.card (Sylow 3 N) % 3 = 1 % 3 at hcount; omega
    have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero U'.index_ne_zero_of_finite) U'.card_dvd_index
    have hlow : 4 ≤ 40 / N.index := hidx ▸ hfour.trans hu
    have test' : ∀ i ∈ (40 : ℕ).divisors, i ≠ 1 → 4 ≤ 40 / i →
        (i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 8) ∨ i = 10 := by decide
    rcases test' _ (Nat.mem_divisors.mpr ⟨hdN, by decide⟩) hne hlow with hsmall | hten
    · exact order3240_no_small_index hG hrad N hsmall
    · exact order3240_no_index_ten hG hrad N hten

end Erdos1160
