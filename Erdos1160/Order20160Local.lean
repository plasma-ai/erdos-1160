module

public import Erdos1160.Order20160Three

import all Erdos1160.Order7560ThreeSylow

/-!
# Restrictions on two more Sylow counts at order 20160
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

theorem two_counts (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 2 G) = 63 ∨ Nat.card (Sylow 2 G) = 105 ∨ Nat.card (Sylow 2 G) = 315 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hp, hi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 315) hG (by decide)
  let N := normalizer (P : Set G)
  have hn : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
    · rw [he, card_bot] at hp
      contradiction
    · rw [he, card_top, hG] at hp
      contradiction
  have hu := h N hn
  have hl : 55 < Nat.card (Sylow 2 G) := by
    rw [P.card_eq_index_normalizer]
    change 55 < N.index
    by_contra! hle
    have ht := Nat.mul_le_mul hu hle
    rw [N.card_mul_index, hG] at ht
    omega
  have ht : ∀ d ∈ (315 : ℕ).divisors, 55 < d → d = 63 ∨ d = 105 ∨ d = 315 := by decide +kernel
  exact ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩) hl

theorem counts_of_three_index (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (hs : Nat.card (Sylow 3 G) = 112) :
    Nat.card (Sylow 5 G) = 56 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2240) hG (by decide)).1
  have hn : Nat.card N = 180 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at he
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (by rw [hn]; decide)
  let U := zpowers (x : G)
  have hU : Nat.card U = 5 := (Nat.card_zpowers _).trans ((orderOf_coe x).trans hx)
  let Q : Sylow 5 G := Sylow.ofCard U (by rw [hU, hG]; decide +kernel)
  have hc : U ≤ centralizer (P : Set G) :=
    SeedThirteen.centralizes_of_fixed_divisor P.toSubgroup U Q.isPGroup'
      (zpowers_le.mpr x.property) (by rw [hp]; decide +kernel)
  let M := normalizer (Q : Set G)
  have hPM : P.toSubgroup ≤ M :=
    (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)
  have hd := card_dvd_of_le hPM
  rw [hp] at hd
  have he := M.card_mul_index
  rw [← Q.card_eq_index_normalizer, hG] at he
  rcases (remaining_sylow_counts G hG h).1 with hi | hi | hi | hi
  · exact hi
  all_goals rw [hi] at he; omega

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.two_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.two_counts

/-- info: 'Erdos1160.Order20160.counts_of_three_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.counts_of_three_index
