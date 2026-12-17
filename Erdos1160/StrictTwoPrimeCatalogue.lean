module

public import Erdos1160.OddPartTwoPrimesRelativeCount
public import Erdos1160.Hypotheses

import Erdos1160.PowerMonotone
import Erdos1160.HigmanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform catalogue budget for prime-times-prime-power odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Bits for the catalogue of binary-core quotients at odd part `q = r * p ^ v`. -/
def twoPrimeCatalogueBits (q v : ℕ) : ℕ :=
  ((q + 1) * q.factorial ^ (q + v + 1)).log2 + 1

/-- The exact five-step Higman increment pays for this catalogue and the
relative action at every binary exponent occurring below the endpoint. -/
def FitsStrictTwoPrimeCatalogue (m q : ℕ) : Prop :=
  32 ≤ q ∧ ∃ r p v : ℕ, r.Prime ∧ p.Prime ∧ r ≠ 2 ∧ r < p ∧ q = r * p ^ v ∧
    27 * (2 * (m - 6) * (v + 1) + twoPrimeCatalogueBits q v + 17) ≤
      3 * (m - 6) ^ 2 + 90 * (m - 6) + 40

/-- A qualifying order pays the full order-counting factor and one part in 128. -/
theorem mul_two_prime_catalogue_order_count_le {m a q : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hq : FitsStrictTwoPrimeCatalogue m q) (hn : 2 ^ a * q < 2 ^ m) :
    128 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  obtain ⟨hq32, r, p, v, hr, hp, hr2, hrp, hqp, hbudget⟩ := hq
  let b := m - 6
  have hb : 250 ≤ b := by dsimp [b]; omega
  have hm' : b + 6 = m := by dsimp [b]; omega
  have hab : a ≤ b := by
    have h : 2 ^ (a + 5) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ hq32).trans_lt hn
    have h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h
    omega
  let k := twoPrimeCatalogueBits q v
  have hcat : (q + 1) * q.factorial ^ (q + v + 1) ≤ 2 ^ k := Nat.lt_log2_self.le
  let e := b ^ 2 + 2 * b * (v + 1) + k
  have hrel : g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ e := calc
    _ ≤ _ := g_two_pow_mul_odd_prime_times_prime_power_le a hr hp hr2 hrp hqp
    _ ≤ g (2 ^ a) * (2 ^ k * 2 ^ (b ^ 2 + 2 * b * (v + 1))) := by
      gcongr
    _ = _ := by rw [← pow_add, Nat.add_comm k]
  have hrelR : (g (2 ^ a * q) : ℝ) ≤ (g (2 ^ a) : ℝ) * (2 : ℝ) ^ e := by exact_mod_cast hrel
  have hmono : (g (2 ^ a) : ℝ) ≤ (g (2 ^ b) : ℝ) := by exact_mod_cast g_pow_mono hab
  have hpow := hmono.trans (hpower b (by omega))
  have hbudgetR : (27 : ℝ) * (2 * b * ((v : ℝ) + 1) + k + 17) ≤
      3 * (b : ℝ) ^ 2 + 90 * b + 40 := by exact_mod_cast hbudget
  have hexp : (7 : ℝ) + m + 4 + (higmanExponent (b + 1) - b) + e ≤ higmanExponent m := by
    rw [← hm']
    dsimp [e]
    unfold higmanExponent
    push_cast
    nlinarith only [hbudgetR]
  have hreal : (128 : ℝ) * (2 : ℝ) ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := calc
    _ ≤ 128 * (2 : ℝ) ^ m * ((16 * (2 : ℝ) ^ (higmanExponent (b + 1) - b)) * (2 : ℝ) ^ e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hrelR.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    _ = (2 : ℝ) ^ ((7 : ℝ) + m + 4 + (higmanExponent (b + 1) - b) + e) := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) by norm_num,
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_natCast]
      simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hreal

open Classical in
/-- All qualifying odd parts together use one part in 128 from exponent 256. -/
theorem mul_sum_strict_two_prime_catalogue_le {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m) :
    128 * (∑ n ∈ Ico 1 (2 ^ m) with FitsStrictTwoPrimeCatalogue m (oddPart n), g n) ≤
      g (2 ^ m) := by
  let s := (Ico 1 (2 ^ m)).filter fun n => FitsStrictTwoPrimeCatalogue m (oddPart n)
  have hcard : s.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ s, 128 * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _n ∈ s, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, hq⟩ := mem_filter.mp hn
      have hlt := (mem_Ico.mp hi).2
      rw [← two_pow_mul_oddPart n] at hlt ⊢
      exact mul_two_prime_catalogue_order_count_le hpower hm hq hlt
    _ = s.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- Every fixed prime-times-prime-power odd part above 31 enters the joint
catalogue once the endpoint exceeds this explicit threshold. -/
theorem fitsStrictTwoPrimeCatalogue_of_cutoff {m q r p v : ℕ} (hq : 32 ≤ q)
    (hr : r.Prime) (hp : p.Prime) (hr2 : r ≠ 2) (hrp : r < p) (heq : q = r * p ^ v)
    (hm : 54 * (v + 1) + 27 * (twoPrimeCatalogueBits q v + 17) + 6 ≤ m) :
    FitsStrictTwoPrimeCatalogue m q := by
  refine ⟨hq, r, p, v, hr, hp, hr2, hrp, heq, ?_⟩
  let b := m - 6
  let k := twoPrimeCatalogueBits q v
  have hparts (x y z : ℕ) (h : x + y + 6 ≤ z) : x ≤ z - 6 ∧ y ≤ z - 6 := by omega
  obtain ⟨hc, hk⟩ : 54 * (v + 1) ≤ b ∧ 27 * (k + 17) ≤ b := hparts _ _ _ hm
  have hh := Nat.mul_le_mul_left b hc
  change 27 * (2 * b * (v + 1) + k + 17) ≤ 3 * b ^ 2 + 90 * b + 40
  nlinarith only [hh, hk]

set_option exponentiation.threshold 6313 in
/-- Odd parts 33, 35 and 39 all qualify at the strict cutoff. -/
theorem fitsStrictTwoPrimeCatalogue_of_thirtyThree_or_thirtyFive_or_thirtyNine
    {m q : ℕ} (hm : 256 ≤ m) (hq : q = 33 ∨ q = 35 ∨ q = 39) :
    FitsStrictTwoPrimeCatalogue m q := by
  have hfit {r p : ℕ} (hq32 : 32 ≤ q) (hr : r.Prime) (hp : p.Prime)
      (hr2 : r ≠ 2) (hrp : r < p) (heq : q = r * p ^ 1) (hk : twoPrimeCatalogueBits q 1 ≤ 6313) :
      FitsStrictTwoPrimeCatalogue m q := by
    refine ⟨hq32, r, p, 1, hr, hp, hr2, hrp, heq, ?_⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 250 ≤ m - 6 by omega)
    rw [hc]
    nlinarith only [hk, Nat.zero_le (c ^ 2)]
  rcases hq with rfl | rfl | rfl
  · exact hfit (r := 3) (p := 11) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl (by decide +kernel)
  · exact hfit (r := 5) (p := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl (by decide +kernel)
  · exact hfit (r := 3) (p := 13) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_strict_two_prime_catalogue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_strict_two_prime_catalogue_le

/-- info: 'Erdos1160.fitsStrictTwoPrimeCatalogue_of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fitsStrictTwoPrimeCatalogue_of_cutoff

/-- info: 'Erdos1160.fitsStrictTwoPrimeCatalogue_of_thirtyThree_or_thirtyFive_or_thirtyNine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fitsStrictTwoPrimeCatalogue_of_thirtyThree_or_thirtyFive_or_thirtyNine
