module

public import Erdos1160.Order20160Binary

import Erdos1160.PrimePairLocalNormalizers

/-! # Local normalizers at orders divisible by sixteen -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxHeartbeats 3200000

variable {G : FiniteGrp.{0}}

local instance binaryMarksTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance binaryMarksThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance binaryMarksFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance binaryMarksSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

theorem not_320 (hG : Nat.card G = 20160) (h : Remaining G) (H : Subgroup G) :
    Nat.card H ≠ 320 := by
  intro he
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [he]; decide)
  have hp (P : Sylow 5 G) : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  obtain ⟨v, hv, h5, hd, hm⟩ := exists_local_prime_normalizer_divisor hp H
    ((orderOf_coe x).trans hx) x.property
  rw [hG, h.2.2.2.2.1] at hv
  rw [he] at hd hm
  exact (by decide +kernel : ∀ v ∈ (10 : ℕ).divisors, 5 ∣ v → v ∣ 320 → ¬ 320 / v ≡ 1 [MOD 5])
    v hv h5 hd hm

theorem not_112_dvd (hG : Nat.card G = 20160) (h : Remaining G) (H : Subgroup G)
    (hb : Nat.card H ≤ 360) : ¬ 112 ∣ Nat.card H := by
  intro he
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 7
    ((by decide : 7 ∣ 112).trans he)
  have hp (P : Sylow 7 G) : Nat.card P = 7 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  obtain ⟨v, hv, h7, hd, hm⟩ := exists_local_prime_normalizer_divisor hp H
    ((orderOf_coe x).trans hx) x.property
  rw [hG, h.2.2.2.2.2.1] at hv
  have hpos : 0 < Nat.card H := Nat.card_pos
  have ht : Nat.card H ∈ ({112, 224, 336} : Finset ℕ) := by simp; omega
  exact (by decide +kernel : ∀ n ∈ ({112, 224, 336} : Finset ℕ), ∀ v ∈ (21 : ℕ).divisors,
    7 ∣ v → v ∣ n → ¬ n / v ≡ 1 [MOD 7]) _ ht v hv h7 hd hm

theorem abelian_of_sixteen (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) (hd : Nat.card D = 16)
    (ho : 3 ∣ Nat.card (normalizer (D : Set G)) ∨ 5 ∣ Nat.card (normalizer (D : Set G))) :
    IsMulCommutative D := by
  rcases ho with ho | ho
  · obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (D : Set G)) 3 ho
    exact isMulCommutative_of_order_sixteen_fixed_free_cube hd (D.normalizerMonoidHom g)
      (by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one])
      (odd_fixed hG h D (by rw [hd]; decide) (by decide : ¬ 3 ∣ 64) g hg)
  let Z := (center D).map D.subtype
  have hz : Nat.card Z = Nat.card (center D) := card_map_of_injective D.subtype_injective
  have hle : normalizer (D : Set G) ≤ normalizer (Z : Set G) := by
    intro g hg
    apply mem_normalizer_iff_map_conj_eq.mpr
    have he := characteristic_iff_map_eq.mp (inferInstance : (center D).Characteristic)
      (D.normalizerMonoidHom ⟨g, hg⟩)
    have hm := congrArg (Subgroup.map D.subtype) he
    rw [map_map] at hm
    unfold Z
    rw [map_map]
    exact hm
  have hdiv := (center D).card_subgroup_dvd_card
  rw [hd, ← hz] at hdiv
  have hm := odd_mod hG h Z (hdiv.trans (by decide : 16 ∣ 64)) (by decide : ¬ 5 ∣ 64)
    (ho.trans (card_dvd_of_le hle))
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial (center D) := (IsPGroup.of_card (p := 2) (n := 4) hd).center_nontrivial
  have hn : 1 < Nat.card (center D) := Finite.one_lt_card
  have hf : Nat.card Z = 16 :=
    (by decide : ∀ d ∈ (16 : ℕ).divisors, 1 < d → d ≡ 1 [MOD 5] → d = 16) _
      (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (by omega) hm
  have he := (center D).eq_top_of_card_eq (hz.symm.trans (hf.trans hd.symm))
  exact isMulCommutative_iff.mpr fun a b => mem_center_iff.mp
    (show b ∈ center D from he ▸ mem_top b) a

end Erdos1160.Order20160
