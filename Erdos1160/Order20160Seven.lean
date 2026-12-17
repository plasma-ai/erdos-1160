module

public import Erdos1160.Order20160Local
public import Erdos1160.Order20160Tests

import Erdos1160.Order10080CentralizerMarks
import all Erdos1160.SevenColumn

/-! # The Sylow seven-subgroups at order 20160 -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order20160

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem two_case {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n t c : ℕ} (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (hn' : n = 20160)
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hC' : Nat.card (centralizer (P : Set G)) = 7 * c)
    (hN : Nat.card (normalizer (P : Set G)) = 7 * c * t)
    (hc : 2 ∣ c) (ht' : t = 2) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn₀ : 2 ∣ n ∧ n ≤ 30240 := by rw [hn']; decide
  obtain ⟨a, b, ht, _, hsize, hC, v, s, h, D, E, hs, hve, hne, hk, hE, hn, hw,
    u, hu, f, hsum, _, htr, hres⟩ := prime_character_constraints hns P hP
  have he : b = c := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (hC.symm.trans hC')
  subst b
  have hcpos : 0 < 7 * c := hC ▸ Nat.card_pos
  have ha : a = t := Nat.eq_of_mul_eq_mul_left hcpos (hsize.symm.trans hN)
  subst a
  rw [hG] at hu hsum
  have hforce (b : ℕ) (hb : b ∈ forcedDegrees t) :
      ∃ z : Irr G, z ≠ Irr.one ∧ z.degreeNat = b ∧
        ¬ (7 : ℤ) ∣ (v z - if z ∈ E then t * s else 0) ∧
        (7 : ℤ) ∣ (b : ℤ) - (v z - if z ∈ E then t * s else 0) := by
    by_contra! hnone
    have htest : characterSearch n 7 t 2 1 b = false := by
      subst t
      rw [hn']
      exact test_seven_two b hb
    apply Bool.false_ne_true (htest.symm.trans ?_)
    refine characterSearch_of_rows (by decide) ht Irr.degreeNat Irr.one degree_one
      (degree_mem hG hn₀.1 hns) (degree_sum hG) v s h D 1 E hs hve hne hk
      (.inr (one_dvd _)) hE hn hw ?_
    intro z hz
    by_cases hzero : (7 : ℤ) ∣ (v z - if z ∈ E then t * s else 0)
    · exact .inl hzero
    obtain ⟨hv, hge, _⟩ := (hres 0 (.inl rfl) z hz).resolve_left hzero
    refine .inr ⟨hv, .inr (hge.resolve_left (by omega)), fun he => ?_⟩
    exact hnone z hz he hzero (he ▸ hv)
  obtain ⟨x, hxe, hx, hxv, _⟩ := hforce 15 (by unfold forcedDegrees; split <;> simp)
  let d := if t = 2 then 16 else 32
  have hd : d = 16 ∨ d = 32 := by unfold d; split <;> simp
  obtain ⟨z, hze, hz, hzv, hzr⟩ := hforce d (by unfold d forcedDegrees; split <;> simp)
  have hcard : 0 < E.card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', zero_mul] at hk
    contradiction
  have hzE := exceptional_entry v Irr.one E s h (by omega : t ≤ 3) hs hve hne hcard
    (fun i hi => (hE i hi).2) hn z hze hd hzr
  have hD : D = d := (hE z hzE).1.symm.trans hz
  have hx' : x ∉ E := by
    intro hxE
    have := (hE x hxE).1
    omega
  have h15 := htr x hxe hc hxv
  rw [hx] at h15
  have htrace (i : Irr G) (hi : i ∈ E) : TraceAtInvolution 7 u d (f i) := by
    have hd' := (hE i hi).1.trans hD
    rw [← hd']
    apply htr i (fun he => hne (he ▸ hi)) hc
    simpa only [ite_eq_left hi, (hE i hi).2, Nat.cast_ofNat] using
      (show ¬ (7 : ℤ) ∣ h - t * s by
        rwa [ite_eq_left hzE, (hE z hzE).2] at hzv)
  have hu' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
  have hbound := hsum.trans (show (n : ℤ) ≤ 30240 by omega)
  subst t
  exact sixteen_column hu' f hbound E (by omega) x hx' h15 htrace

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem three_case (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360)
    (P : Sylow 7 G) (hP : Nat.card P = 7) (hN : Nat.card (normalizer (P : Set G)) = 168)
    (hc : Nat.card (centralizer (P : Set G)) = 56) : False := by
  obtain ⟨W, hw, hn⟩ := Order10080.exists_normalized_mark P.toSubgroup hP
    (q := 2) (a := 3) (b := 7) hc rfl (by decide) (by decide +kernel)
  let M := normalizer (W : Set G)
  have hm : M ≠ ⊤ := by
    intro he
    let : W.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W with h | h
    · rw [h, card_bot] at hw; contradiction
    · rw [h, card_top, hG] at hw; contradiction
  have hd : 16 ∣ Nat.card M :=
    Order10080.next_prime_power_dvd_normalizer W Nat.prime_two hw (by rw [hG]; decide)
  have hu := h M hm
  have hPM : P.toSubgroup ≤ M := P.le_normalizer.trans hn
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = (normalizer (P : Set G)).subgroupOf M :=
    (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 168 := by
    rw [hRN]
    exact (Nat.card_congr (subgroupOfEquivOfLe hn).toEquiv).trans hN
  have he := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at he
  have hc' := card_sylow_modEq_one 7 M
  change Nat.card (Sylow 7 M) % 7 = 1 at hc'
  omega

theorem seven_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) : Nat.card (Sylow 7 G) = 960 := by
  classical
  rcases (remaining_sylow_counts G hG h).2 with hr | hr
  · exfalso
    let : Fintype G := Fintype.ofFinite G
    have hns := not_solvable hG
    let P : Sylow 7 G := default
    have hP : Nat.card P = 7 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
    have hN : Nat.card (normalizer (P : Set G)) = 168 := by
      have he := (normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, hr, hG] at he
      omega
    obtain ⟨t, c, ht, hdiv, hsize, hc, _⟩ := prime_character_constraints hns P hP
    have he := hsize.symm.trans hN
    have ht' : ∀ t ∈ (6 : ℕ).divisors, 1 < t → t = 2 ∨ t = 3 ∨ t = 6 := by decide
    rcases ht' _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) ht with rfl | rfl | rfl
    · exact two_case hG hns rfl P hP hc hsize (by omega) rfl
    · exact three_case G hG h P hP hN (by rw [hc]; omega)
    · have heven : 2 ∣ Nat.card G := by rw [hG]; decide
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 heven
      have htest := test_of_full_normalizer (by decide) heven hns y P hy
        (fun _ h => (h (by rw [hc]; omega)).elim) hP hc hsize (by omega)
      rw [hG, show c = 4 by omega, test_seven_six] at htest
      contradiction
  · exact hr

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.seven_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.seven_count
