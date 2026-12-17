module

public import Erdos1160.Order20160Transfer

/-! # Excluding commuting elements of orders three and five -/

@[expose] public section

open Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order20160

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

local instance threeMixed : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance fiveMixed : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem normal_five {C : Type} [Group C] [Finite C]
    (K : Subgroup C) [K.Normal] (hk : Nat.card K ∣ 2240) (hb : Nat.card K ≤ 40)
    (h5 : 5 ∣ Nat.card K) : ∃ U : Subgroup C, U.Normal ∧ Nat.card U = 5 := by
  obtain ⟨m, hm⟩ := h5
  have htest : ∀ n ∈ (2240 : ℕ).divisors, n ≤ 40 → 5 ∣ n → n ∣ 280 := by decide +kernel
  have hd := htest _ (Nat.mem_divisors.mpr ⟨hk, by decide⟩) hb ⟨m, hm⟩
  rw [hm, show 280 = 5 * 56 by decide] at hd
  have hm56 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hd
  have hn : ¬ 5 ∣ m := fun h => (by decide : ¬ 5 ∣ 56) (h.trans hm56)
  let S : Sylow 5 K := default
  obtain ⟨hs, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := m) hm hn
  have hd' := S.card_dvd_index.trans (hi.dvd.trans hm56)
  have hbound : Nat.card (Sylow 5 K) ≤ 8 := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero S.toSubgroup.index_ne_zero_of_finite) S.card_dvd_index
    omega
  have hs1 : Nat.card (Sylow 5 K) = 1 :=
    (by decide : ∀ d ∈ (56 : ℕ).divisors, d ≤ 8 → d ≡ 1 [MOD 5] → d = 1) _
      (Nat.mem_divisors.mpr ⟨hd', by decide⟩) hbound (card_sylow_modEq_one 5 K)
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hs1.le
  let : S.toSubgroup.Characteristic := S.characteristic_of_normal S.normal_of_subsingleton
  exact ⟨S.toSubgroup.map K.subtype, inferInstance,
    (card_map_of_injective K.subtype_injective).trans hs⟩

theorem many_fives (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (ht : Nat.card (Sylow 3 G) = 1120) :
    Nat.card (Sylow 5 G) = 2016 := by
  classical
  rcases five_count G hG h with hr | hr
  · exfalso
    let : Fintype G := Fintype.ofFinite G
    have hns := not_solvable hG
    let P : Sylow 5 G := default
    have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
    have hN : Nat.card (normalizer (P : Set G)) = 60 := by
      have he := (normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, hr, hG] at he
      omega
    obtain ⟨t, c, ht', hdiv, hsize, hc, _⟩ := prime_character_constraints hns P hP
    have h3 : 3 ∣ Nat.card (centralizer (P : Set G)) := by
      have htest : ∀ t ∈ (4 : ℕ).divisors, 1 < t → t = 2 ∨ t = 4 := by decide
      rcases htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) ht' with rfl | rfl <;> omega
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 3 h3
    let x : G := z.val
    have hx : orderOf x = 3 := (orderOf_coe z).trans hz
    have hx' : x ≠ 1 := by intro he; rw [he, orderOf_one] at hx; contradiction
    obtain ⟨Q, hq⟩ :=
      (IsPGroup.of_card (p := 3) (n := 1) ((Nat.card_zpowers x).trans hx)).exists_le_sylow
    let C := centralizer ({x} : Set G)
    have hPC : P.toSubgroup ≤ C := by
      intro g hg
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp z.property g hg)
    have hC : C ≠ ⊤ := by
      intro he
      let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3)
        (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 2240) hG (by decide)).1
      have hproper : Q.toSubgroup ≠ ⊤ := by
        intro he
        have hp :=
          (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 2240) hG (by decide)).1
        rw [he, card_top, hG] at hp
        contradiction
      exact hx' (eq_one_of_centralizes_abelian_sylow_normalizer Q hproper
        (zpowers_le.mp hq) (mem_centralizer_iff.mpr fun g _ =>
          (mem_centralizer_iff.mp (show g ∈ C from he ▸ mem_top g) x (Set.mem_singleton x)).symm))
    obtain ⟨K, hnorm, hk, hmul, _⟩ := three_complement hG ht Q (zpowers_le.mp hq) hx'
    change Nat.card C = 9 * Nat.card K at hmul
    have hb := h C hC
    have hd := card_dvd_of_le hPC
    rw [hP] at hd
    obtain ⟨U, hu, hU⟩ := normal_five K hk (by omega) (by omega)
    let E := U.map C.subtype
    have hE : Nat.card E = 5 := (card_map_of_injective C.subtype_injective).trans hU
    let V : Sylow 5 G := Sylow.ofCard E (by rw [hE, hG]; decide +kernel)
    have hCV : C ≤ normalizer (V : Set G) := by
      apply (normal_subgroupOf_iff_le_normalizer (show E ≤ C from map_subtype_le U)).mp
      change ((U.map C.subtype).comap C.subtype).Normal
      rwa [comap_map_eq_self_of_injective C.subtype_injective]
    have he := (normalizer (V : Set G)).card_mul_index
    rw [← V.card_eq_index_normalizer, hr, hG] at he
    have h9 : 9 ∣ Nat.card (normalizer (V : Set G)) :=
      (show 9 ∣ Nat.card C from ⟨_, hmul⟩).trans (card_dvd_of_le hCV)
    omega
  · exact hr

end Erdos1160.Order20160
