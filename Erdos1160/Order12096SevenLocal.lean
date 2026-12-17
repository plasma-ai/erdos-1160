module

public import Erdos1160.Order12096SylowSeven
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SylowCore

/-! # Subgroups with seven-free normalizer at order 12096 -/

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order12096_seven_free_small_normalizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12096) (hns : ¬ Group.IsSolvable G) (L : Subgroup G)
    (hc : Nat.card L ∈ ({4,9,27} : Finset ℕ)) : ¬ 7 ∣ Nat.card (normalizer (L : Set G)) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let N := normalizer (L : Set G)
  let T := L.subgroupOf N
  let : T.Normal := L.normal_in_normalizer
  have hT : Nat.card T = Nat.card L := Nat.card_congr (subgroupOfEquivOfLe L.le_normalizer).toEquiv
  have h7 : ¬ 7 ∣ Nat.card L := by
    revert hc
    generalize Nat.card L = c
    intro hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  intro hd
  have he : Nat.card T * Nat.card (N ⧸ T) = Nat.card N := by rw [← index_eq_card, card_mul_index]
  have hdiv : 7 ∣ Nat.card (N ⧸ T) := (Nat.prime_seven.dvd_mul.mp (he ▸ hd)).resolve_left (hT ▸ h7)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N ⧸ T) 7 hdiv
  let B := zpowers x
  let U := B.comap (QuotientGroup.mk' T)
  let K := U.map N.subtype
  have hidx : U.index = B.index := B.index_comap_of_surjective (QuotientGroup.mk'_surjective _)
  have hB : Nat.card B = 7 := (Nat.card_zpowers _).trans hx
  have hK : Nat.card K = 7 * Nat.card L := by
    rw [show Nat.card K = Nat.card U from card_map_of_injective N.subtype_injective]
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero B.index_ne_zero_of_finite)
    calc
      _ = Nat.card N := hidx ▸ U.card_mul_index
      _ = Nat.card L * (Nat.card B * B.index) := by rw [card_mul_index, ← hT, he]
      _ = 7 * Nat.card L * B.index := by rw [hB]; ring
  let V : Sylow 7 K := default
  have hv := sylow_card_index_of_card_eq_prime_pow_mul V (a := 1) (k := Nat.card L) hK h7
  have hdV : Nat.card (Sylow 7 K) ∣ Nat.card L := hv.2 ▸ V.card_dvd_index
  have ht : ∀ b ∈ ({4,9,27} : Finset ℕ), ∀ d ∈ b.divisors, d ≡ 1 [MOD 7] → d = 1 := by decide +kernel
  have hcount := ht _ hc _ (Nat.mem_divisors.mpr ⟨hdV,Nat.card_pos.ne'⟩) (card_sylow_modEq_one _ _)
  let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let : V.toSubgroup.Normal := V.normal_of_subsingleton
  let W := V.toSubgroup.map K.subtype
  have hW : Nat.card W = 7 := (card_map_of_injective K.subtype_injective).trans hv.1
  have hwidx : ¬ 7 ∣ W.index := by rw [index_eq_card_div, hG, hW]; decide
  let P := (IsPGroup.of_card (p := 7) (n := 1) hW).toSylow hwidx
  have hKW : K ≤ normalizer (P : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le V.toSubgroup)).mp
    change ((V.toSubgroup.map K.subtype).comap K.subtype).Normal
    rw [comap_map_eq_self_of_injective K.subtype_injective]
    infer_instance
  have hn := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, simple_order12096_sylow_sevens G hG hns, hG] at hn
  have h42 : Nat.card (normalizer (P : Set G)) = 42 := by omega
  have hbad : 7 * Nat.card L ∣ 42 := h42 ▸ hK ▸ card_dvd_of_le hKW
  have ht' : ∀ b ∈ ({4,9,27} : Finset ℕ), ¬ 7 * b ∣ 42 := by decide
  exact ht' _ hc hbad

end Erdos1160.SeedFourteen
