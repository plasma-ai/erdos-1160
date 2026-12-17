module

public import Erdos1160.BoundedOddPartFiniteSum
public import Erdos1160.OddPartTwoPrimesRelativeCount

import Erdos1160.HigmanBound
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eventual weighted counts for odd parts that are prime times prime power
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

private def primeTimesPrimePowerCatalogueBits (q v : ℕ) : ℕ :=
  ((q + 1) * q.factorial ^ (q + v + 1)).log2 + 1

private def primeTimesPrimePowerBinaryCutoff (q v : ℕ) : ℕ :=
  9 * (2 * (v + 1) + primeTimesPrimePowerCatalogueBits q v + 14)

private theorem mul_prime_times_prime_power_order_count_le
    {M C L m a q r p v : ℕ} (hpower : PowerUpperBound M C)
    (hr : r.Prime) (hp : p.Prime) (hr2 : r ≠ 2) (hrp : r < p) (hq : q = r * p ^ v)
    (hq32 : 32 ≤ q) (hcut : M ≤ a + 1)
    (ha : primeTimesPrimePowerBinaryCutoff q v ≤ a)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * q < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let k := primeTimesPrimePowerCatalogueBits q v
  let t := m - (a + 1)
  have hstep : a + 5 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hq32).trans_lt hn
  have ht : 5 ≤ t := by omega
  have hmt : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hgap := higmanExponent_add_relative_gap_ge a t ht
  rw [hmt] at hgap
  have hmtR : (a : ℝ) + 1 + t = m := by exact_mod_cast hmt
  have htR : (5 : ℝ) ≤ t := by exact_mod_cast ht
  change 9 * (2 * (v + 1) + k + 14) ≤ a at ha
  have haR : (9 : ℝ) * (2 * ((v : ℝ) + 1) + k + 14) ≤ a := by exact_mod_cast ha
  have ha3 : (3 : ℝ) ≤ a := by
    linarith only [haR, show (0 : ℝ) ≤ v by positivity, show (0 : ℝ) ≤ k by positivity]
  have ha3N : 3 ≤ a := by exact_mod_cast ha3
  have hm : 7 ≤ m := by omega
  have hcost : (a : ℝ) ^ 2 + 2 * a * ((v : ℝ) + 1) + k + 2 * m ≤
      2 / 9 * (a : ℝ) ^ 2 * t := by
    have hsmall : (a : ℝ) * (2 * ((v : ℝ) + 1) + 2) + k + 12 ≤ (a : ℝ) ^ 2 / 9 := by
      have hmul := mul_le_mul_of_nonneg_left haR (show (0 : ℝ) ≤ a by positivity)
      have hrest := mul_nonneg (show (0 : ℝ) ≤ a - 1 by linarith only [ha3])
        (show (0 : ℝ) ≤ k + 12 by positivity)
      nlinarith only [hmul, hrest]
    have hsq : (9 : ℝ) ≤ (a : ℝ) ^ 2 := by
      nlinarith only [ha3, sq_nonneg ((a : ℝ) - 3)]
    have hlarge := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr htR)
    nlinarith only [hsmall, hlarge, hmtR]
  have hcoef : (((2 : ℕ) ^ (a ^ 2 + 2 * a * (v + 1) + k) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hcost, hgap]
  have hcatalogue : (q + 1) * q.factorial ^ (q + v + 1) ≤ 2 ^ k :=
    (Nat.lt_log2_self (n := (q + 1) * q.factorial ^ (q + v + 1))).le
  have hstructN : g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 2 * a * (v + 1) + k) := calc
    _ ≤ g (2 ^ a) * ((q + 1) * q.factorial ^ (q + v + 1) * 2 ^ (a ^ 2 + 2 * a * (v + 1))) :=
      g_two_pow_mul_odd_prime_times_prime_power_le a hr hp hr2 hrp hq
    _ ≤ g (2 ^ a) * (2 ^ k * 2 ^ (a ^ 2 + 2 * a * (v + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcatalogue)
    _ = _ := by rw [← pow_add, add_comm k (a ^ 2 + 2 * a * (v + 1))]
  have hstruct : (g (2 ^ a * q) : ℝ) ≤
      (g (2 ^ a) : ℝ) * (((2 : ℕ) ^ (a ^ 2 + 2 * a * (v + 1) + k) : ℕ) : ℝ) := by
    exact_mod_cast hstructN
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hcount : (g (2 ^ a * q) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    refine hstruct.trans ?_
    calc
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
          (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
        mul_le_mul (hpower a hcut) hcoef (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * m) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [show (0 : ℝ) ≤ a by positivity])) (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * g (2 ^ a * q) ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

open Classical in
/-- A fixed odd part `q = r * p ^ v` with `q ≥ 32` and odd primes `r < p`
fits any fixed share of the dyadic count eventually. -/
theorem eventually_mul_sum_odd_prime_times_prime_power_le
    {M C q r p v : ℕ} (hpower : PowerUpperBound M C)
    (hr : r.Prime) (hp : p.Prime) (hr2 : r ≠ 2) (hrp : r < p)
    (hq : q = r * p ^ v) (hq32 : 32 ≤ q) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, g n) ≤ g (2 ^ m) := by
  let A := max M (primeTimesPrimePowerBinaryCutoff q v)
  have hhigh : ∀ᶠ m : ℕ in atTop, ∀ n, 0 < n → n < 2 ^ m → oddPart n ≤ q →
      oddPart n = q → A ≤ n.factorization 2 →
      (2 * L) * 2 ^ m * g n ≤ g (2 ^ m) := by
    refine eventually_atTop.2 ⟨2 * L * C, ?_⟩
    intro m hm n _ hnm _ hn ha
    have heq : 2 ^ n.factorization 2 * q = n := hn ▸ two_pow_mul_oddPart n
    have hbudget : (2 * L) * C ≤ 2 ^ m := hm.trans (Nat.lt_two_pow_self (n := m)).le
    rw [← heq] at hnm ⊢
    exact mul_prime_times_prime_power_order_count_le hpower hr hp hr2 hrp hq hq32
      ((le_max_left _ _).trans (ha.trans (Nat.le_succ _))) ((le_max_right _ _).trans ha) hbudget hnm
  have h := eventually_mul_sum_bounded_odd_parts_le (· = q) q A L hhigh
  simpa only [show ∀ b : ℕ, b ≤ q ∧ b = q ↔ b = q from fun b =>
    ⟨And.right, fun hb => ⟨hb.le, hb⟩⟩] using h

open Classical in
/-- Odd part thirty-five fits any fixed share of the dyadic count eventually. -/
theorem eventually_mul_sum_odd_thirty_five_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 35, g n) ≤ g (2 ^ m) :=
  eventually_mul_sum_odd_prime_times_prime_power_le (v := 1)
    hpower Nat.prime_five Nat.prime_seven (by decide) (by decide) rfl (by decide) L

end Erdos1160

/--
info: 'Erdos1160.eventually_mul_sum_odd_thirty_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_odd_thirty_five_le
