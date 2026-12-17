module

public import Erdos1160.OrderThreeHundredCentral
import Erdos1160.OrderTwelveCharacteristic
import Erdos1160.Order1680SimpleNormalizers
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # Subgroups of the alternating factor of an order-300 point stabilizer -/

@[expose] public section

open Subgroup MulAction
namespace Erdos1160.Order12600

abbrev B := alternatingGroup (Fin 5)
abbrev C := Multiplicative (ZMod 5)
abbrev A := C × B

theorem card_B : Nat.card B = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
theorem card_C : Nat.card C = 5 := by change Nat.card (ZMod 5) = 5; simp
theorem card_A : Nat.card A = 300 := by rw [Nat.card_prod, card_C, card_B]

local instance : IsSimpleGroup B := alternatingGroup.isSimpleGroup (by simp)
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem proper_card_le (K : Subgroup B) (hk : K ≠ ⊤) : Nat.card K ≤ 12 := by
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hk (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hd := card_core_quotient_dvd_factorial K
  rw [← index_eq_card, hc, index_bot, card_B] at hd
  have hi : 5 ≤ K.index := by
    by_contra! h
    exact (by decide : ¬ 60 ∣ (4 : ℕ).factorial) (hd.trans (Nat.factorial_dvd_factorial (by omega)))
  have hh := Nat.mul_le_mul_left (Nat.card K) hi
  rw [K.card_mul_index, card_B] at hh
  omega

theorem proper_normalizer {K : Subgroup B} (hk : 1 < Nat.card K) (hb : Nat.card K < 60) :
    normalizer (K : Set B) ≠ ⊤ := by
  intro he
  let : K.Normal := normalizer_eq_top_iff.mp he
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
  · rw [h, card_bot] at hk; omega
  · rw [h, card_top, card_B] at hb; omega

theorem sylow_three_data (P : Sylow 3 B) :
    Nat.card P = 3 ∧ Nat.card (Sylow 3 B) = 10 ∧ Nat.card (normalizer (P : Set B)) = 6 := by
  obtain ⟨hp,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 20) card_B (by decide)
  have hp' : Nat.card P = 3 := hp
  have hn := proper_card_le _ (proper_normalizer (K := P.toSubgroup) (by omega) (by omega))
  change Nat.card (normalizer (P : Set B)) ≤ 12 at hn
  have hd := hi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 B
  have he := (normalizer (P : Set B)).card_mul_index
  rw [← P.card_eq_index_normalizer,card_B] at he
  have hc : Nat.card (Sylow 3 B) = 10 := by
    have test : ∀ n ∈ (20 : ℕ).divisors, n ≡ 1 [MOD 3] → n = 1 ∨ n = 4 ∨ n = 10 := by decide
    rcases test _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hm with h|h|h <;> rw [h] at he <;> omega
  rw [hc] at he
  exact ⟨hp',hc,by omega⟩

theorem sylow_five_data (P : Sylow 5 B) :
    Nat.card P = 5 ∧ Nat.card (Sylow 5 B) = 6 ∧ Nat.card (normalizer (P : Set B)) = 10 := by
  obtain ⟨hp,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 12) card_B (by decide)
  have hp' : Nat.card P = 5 := hp
  have hn := proper_card_le _ (proper_normalizer (K := P.toSubgroup) (by omega) (by omega))
  change Nat.card (normalizer (P : Set B)) ≤ 12 at hn
  have hd := hi ▸ P.card_dvd_index
  have he := (normalizer (P : Set B)).card_mul_index
  rw [← P.card_eq_index_normalizer,card_B] at he
  have hc : Nat.card (Sylow 5 B) = 6 := by
    have test : ∀ n ∈ (12 : ℕ).divisors, n ≡ 1 [MOD 5] → n = 1 ∨ n = 6 := by decide
    rcases test _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one 5 B) with h|h <;> rw [h] at he <;> omega
  rw [hc] at he
  exact ⟨hp',hc,by omega⟩

theorem le_map_normalizer {K : Subgroup B} (R : Subgroup K) [R.Normal] :
    K ≤ normalizer ((R.map K.subtype : Subgroup B) : Set B) := by
  have hh := le_normalizer_map (H := R) K.subtype
  rw [R.normalizer_eq_top, ← MonoidHom.range_eq_map, K.range_subtype] at hh
  exact hh

theorem twelve_eq_normalizer (K : Subgroup B) (hk : Nat.card K = 12) :
    ∃ P : Sylow 2 B, K = normalizer (P : Set B) := by
  obtain ⟨L,hl,hs⟩ := exists_characteristic_three_or_four_of_card_twelve hk
  let : L.Characteristic := hl
  let R := L.map K.subtype
  have hr : Nat.card R = Nat.card L := card_map_of_injective K.subtype_injective
  have hle := le_map_normalizer L
  rcases hs with h | h
  · let P : Sylow 3 B := Sylow.ofCard R (by rw [hr,h,card_B]; decide +kernel)
    have hh : Nat.card K ≤ Nat.card (normalizer (P : Set B)) := card_le_of_le hle
    rw [hk,(sylow_three_data P).2.2] at hh
    omega
  · let P : Sylow 2 B := Sylow.ofCard R (by rw [hr,h,card_B]; decide +kernel)
    refine ⟨P,eq_of_le_of_card_ge hle ?_⟩
    rw [hk]
    exact proper_card_le _ (proper_normalizer (by change 1 < Nat.card R; omega) (by change Nat.card R < 60; omega))

theorem sylow_two_data (P : Sylow 2 B) :
    Nat.card P = 4 ∧ Nat.card (Sylow 2 B) = 5 ∧ Nat.card (normalizer (P : Set B)) = 12 := by
  let : IsPretransitive B (Fin 5) := alternatingGroup.isPretransitive_of_three_le_card _ (by simp)
  let K := stabilizer B (0 : Fin 5)
  have hi : K.index = 5 := (index_stabilizer_of_transitive B (0 : Fin 5)).trans (Nat.card_fin _)
  have hh := K.card_mul_index
  rw [hi,card_B] at hh
  have hk : Nat.card K = 12 := by omega
  obtain ⟨Q,hQ⟩ := twelve_eq_normalizer K hk
  have hc := Q.card_eq_index_normalizer.trans ((congrArg Subgroup.index hQ).symm.trans hi)
  have he := (normalizer (P : Set B)).card_mul_index
  rw [← P.card_eq_index_normalizer,hc,card_B] at he
  exact ⟨(sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 15) card_B (by decide)).1,hc,by omega⟩

end Erdos1160.Order12600
