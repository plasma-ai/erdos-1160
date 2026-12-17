module

public import Erdos1160.Order20160Index
public import Erdos1160.OrderTwoHundredFiftyTwo

import Erdos1160.SeedThirteenPrimeSocleDivisors

/-!
# Proper overgroups of a Sylow seven-subgroup

A proper subgroup containing elements of orders three and seven
has order 21 or 168 and contains the full seven-normalizer.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

local instance overSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem overgroup_test :
    ∀ d ∈ SeedThirteen.socleFactoredDivisors 20160, d ≤ 360 → 3 ∣ d → ¬ 5 ∣ d → d ≠ 252 →
      ∀ m ∈ (21 : ℕ).divisors, 7 ∣ m → m ∣ d → d / m ≡ 1 [MOD 7] →
        (d = 21 ∨ d = 168) ∧ m = 21 := by decide +kernel

theorem seven_overgroup (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360)
    (Y : Sylow 7 G) (H : Subgroup G) (hne : H ≠ ⊤) (h3 : 3 ∣ Nat.card H)
    (hle : Y.toSubgroup ≤ H) :
    (Nat.card H = 21 ∨ Nat.card H = 168) ∧ normalizer (Y : Set G) ≤ H := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hY : Nat.card Y = 7 := by rw [Y.card_eq_multiplicity, hG]; decide +kernel
  have hn (P : Sylow 7 G) : Nat.card (normalizer (P : Set G)) = 21 := by
    have he := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, seven_count G hG h, hG] at he
    omega
  have h5 : ¬ 5 ∣ Nat.card H := by
    intro hd
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 hd
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := Y) 7 (by rw [hY])
    have he := remaining_generators G hG h (a : G) (b : G) ((orderOf_coe a).trans ha)
      ((orderOf_coe b).trans hb)
    exact hne (top_le_iff.mp (he ▸ sup_le (zpowers_le.mpr a.property)
      (zpowers_le.mpr (hle b.property))))
  have h252 : Nat.card H ≠ 252 := by
    intro he
    obtain ⟨U, hu, hU⟩ := exists_normal_seven_of_card_two_hundred_fifty_two he
    let E := U.map H.subtype
    have hE : Nat.card E = 7 := (card_map_of_injective H.subtype_injective).trans hU
    let V : Sylow 7 G := Sylow.ofCard E (by rw [hE, hG]; decide +kernel)
    have hHV : H ≤ normalizer (V : Set G) := by
      apply (normal_subgroupOf_iff_le_normalizer (show E ≤ H from map_subtype_le U)).mp
      change ((U.map H.subtype).comap H.subtype).Normal
      rwa [comap_map_eq_self_of_injective H.subtype_injective]
    have hv := card_le_of_le hHV
    rw [he, hn V] at hv
    omega
  let A := Y.subtype hle
  let M := normalizer (A : Set H)
  have hA : Nat.card A = 7 := (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hY
  have h7 : 7 ∣ Nat.card M := hA ▸ card_dvd_of_le A.le_normalizer
  have hMN : M.map H.subtype ≤ normalizer (Y : Set G) := by
    rw [show M = _ from (subgroupOf_normalizer_eq hle).symm]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hd := card_dvd_of_le hMN
  rw [card_map_of_injective H.subtype_injective, hn Y] at hd
  have hm : Nat.card H / Nat.card M = Nat.card (Sylow 7 H) :=
    M.index_eq_card_div.symm.trans A.card_eq_index_normalizer.symm
  obtain ⟨hc, h21⟩ := overgroup_test _ (SeedThirteen.socleFactoredDivisors_eq _ ▸
    Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩)
    (h H hne) h3 h5 h252 _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h7 M.card_subgroup_dvd_card
    (by rw [hm]; exact card_sylow_modEq_one 7 H)
  have he := eq_of_le_of_card_ge hMN (by rw [card_map_of_injective H.subtype_injective, hn Y, h21])
  exact ⟨hc, he ▸ map_subtype_le M⟩

end Erdos1160.Order20160
