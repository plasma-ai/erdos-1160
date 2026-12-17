module

public import Erdos1160.Order20160Pairs

import Erdos1160.CrossSylowNormalizerAction
import all Erdos1160.Order7560ThreeSylow

/-!
# The Sylow three-subgroups in the remaining case

Any element of order seven normalizing a subgroup of order nine
centralizes it. This would force nine to divide the normalizer
order of a Sylow seven-subgroup.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem three_counts (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 3 G) = 70 ∨ Nat.card (Sylow 3 G) = 112 ∨
      Nat.card (Sylow 3 G) = 280 ∨ Nat.card (Sylow 3 G) = 1120 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hns := not_solvable hG
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2240) hG (by decide)
  obtain ⟨hm, hr, hc, _⟩ := cross_sylow_count P (by rw [hG]; decide) hns hi
  have hN : Nat.card N = 20160 / Nat.card (Sylow 3 G) := by
    rw [P.card_eq_index_normalizer, ← hG, ← N.card_mul_index,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)]
  have hl : Nat.card N ≤ 360 := h N (by
    intro ht
    rw [P.card_eq_index_normalizer] at hr
    change 1 < N.index at hr
    rw [ht, index_top] at hr
    omega)
  have h7 : ¬ 7 ∣ Nat.card N := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 7 hd
    let U := zpowers (x : G)
    have hU : Nat.card U = 7 := (Nat.card_zpowers _).trans ((orderOf_coe x).trans hx)
    let Q : Sylow 7 G := Sylow.ofCard U (by rw [hU, hG]; decide +kernel)
    have hc : U ≤ centralizer (P : Set G) :=
      SeedThirteen.centralizes_of_fixed_divisor P.toSubgroup U Q.isPGroup'
        (zpowers_le.mpr x.property) (by rw [hP]; decide +kernel)
    let M := normalizer (Q : Set G)
    have hPM : P.toSubgroup ≤ M :=
      (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)
    have hd9 := card_dvd_of_le hPM
    rw [hP] at hd9
    have he := M.card_mul_index
    rw [← Q.card_eq_index_normalizer, hG] at he
    rcases (remaining_sylow_counts G hG h).2 with hs | hs <;> rw [hs] at he <;> omega
  rw [hN] at hl h7
  have ht : ∀ r ∈ (2240 : ℕ).divisors, r ≡ 1 [MOD 3] → 20160 / r ≤ 360 →
      ¬ 7 ∣ 20160 / r → ¬ (2240 / r).Coprime ((3 ^ 2 - 1) * (3 ^ 2 - 3)) →
      r = 70 ∨ r = 112 ∨ r = 280 ∨ r = 1120 := by decide +kernel
  exact ht _ hm hc hl h7 (actual_prime_square_normalizer_not_coprime P hP hi hns)

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.three_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.three_counts
