module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial comparisons for the quadratic Burnside bound
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem quadratic_cubic_le {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * d ^ 2 / 2 ≤ 2 / 27 * n ^ 3 := by
  nlinarith only [mul_nonneg (sq_nonneg (d - 2 * n / 3))
    (show 0 ≤ d + n / 3 by linarith)]

private theorem quadratic_cubic_le_of_small {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hsmall : d ≤ 3 * n / 5) : (n - d) * d ^ 2 / 2 ≤ 9 / 125 * n ^ 3 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hsmall) hd
  have h2 := mul_nonneg (sub_nonneg.mpr hsmall) hn
  have hfactor : 0 ≤ n * (3 * n / 5 + d) - ((3 * n / 5) ^ 2 + 3 * n / 5 * d + d ^ 2) := by
    nlinarith only [h1, h2, sq_nonneg n]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) hfactor]

/-- The identity term and the strata with a large fixed space fit the
effective exponent, allowing two bits per order exponent and ten fixed bits. -/
theorem quadratic_burnside_fixed_rank_exponent_le {n : ℕ} (hn : 256 ≤ n)
    {d : ℝ} (hd : 0 ≤ d) :
    ((n : ℝ) - d) * (d * (d + 1) / 2) - d ^ 2 + (2 * n + 10) ≤
      higmanExponent (n + 1) - n := by
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hn₂ : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPow := mul_nonneg (sub_nonneg.mpr hn₂) hn₀
  have hnCube := mul_nonneg (sub_nonneg.mpr hn₂) (sq_nonneg (n : ℝ))
  unfold higmanExponent
  push_cast
  by_cases hlarge : 3 * (n : ℝ) / 5 ≤ d
  · have hquadratic : (n : ℝ) * d / 2 - 3 * d ^ 2 / 2 ≤ -6 / 25 * (n : ℝ) ^ 2 := by
      have hfactor : 0 ≤ 3 * (d + 3 * (n : ℝ) / 5) / 2 - (n : ℝ) / 2 := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlarge) hfactor]
    nlinarith only [quadratic_cubic_le hn₀ hd, hquadratic, hnPow, hn₂]
  · have hsmall := le_of_lt (lt_of_not_ge hlarge)
    have hquadratic : (n : ℝ) * d / 2 - 3 * d ^ 2 / 2 ≤ (n : ℝ) ^ 2 / 24 := by
      nlinarith only [sq_nonneg (d - (n : ℝ) / 6)]
    nlinarith only [quadratic_cubic_le_of_small hn₀ hd hsmall, hquadratic, hnPow, hnCube, hn₂]

/-- The strata with a small fixed space also fit the effective exponent
with the same allowance for counting the strata. -/
theorem quadratic_burnside_small_fixed_exponent_le {n : ℕ} (hn : 256 ≤ n)
    {d : ℝ} (hd : 0 ≤ d) :
    ((n : ℝ) - d) * (d ^ 2 / 4 + d / 2) + (2 * n + 10) ≤ higmanExponent (n + 1) - n := by
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hn₂ : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hquadratic : ((n : ℝ) - d) * d / 2 ≤ (n : ℝ) ^ 2 / 8 := by
    nlinarith only [sq_nonneg (d - (n : ℝ) / 2)]
  unfold higmanExponent
  push_cast
  nlinarith only [quadratic_cubic_le hn₀ hd, hquadratic, hn₂,
    mul_nonneg (sub_nonneg.mpr hn₂) (sq_nonneg (n : ℝ)),
    mul_nonneg (sub_nonneg.mpr hn₂) hn₀]

/-- For central dimension at most three the raw coefficient count fits the
effective exponent with the same allowance. -/
theorem quadratic_burnside_small_kernel_exponent_le {n : ℕ} (hn : 256 ≤ n)
    {d : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) :
    3 * (d * (d + 1) / 2) + (2 * n + 10) ≤ higmanExponent (n + 1) - n := by
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hn₂ : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : d * (d + 1) / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdn) (show 0 ≤ (n : ℝ) + d + 1 by linarith)]
  have hcount := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 3)
  unfold higmanExponent
  push_cast
  nlinarith only [hcount, hn₂, mul_nonneg (sub_nonneg.mpr hn₂) (sq_nonneg (n : ℝ)),
    mul_nonneg (sub_nonneg.mpr hn₂) hn₀]

/-- Sum the fixed-rank Burnside estimates, with the elementary count when
the central coordinate has dimension below four. -/
theorem sum_quadratic_burnside_bounds_le {n : ℕ} (hn : 256 ≤ n) (f : ℕ → ℝ)
    (hf : ∀ d, d ≤ n →
      f d ≤ if 4 ≤ n - d then
        16 * (d + 1 : ℝ) * (2 : ℝ) ^
          (((n : ℝ) - d) * ((d : ℝ) * (d + 1) / 2) - (d : ℝ) ^ 2) +
        d * (2 : ℝ) ^ (((n : ℝ) - d) * ((d : ℝ) ^ 2 / 4 + d / 2))
      else 4 * (2 : ℝ) ^ (3 * ((d : ℝ) * (d + 1) / 2))) :
    (∑ d ∈ range (n + 1), f d) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * n + 10)
  let X := (2 : ℝ) ^ A
  have hX : 0 ≤ X := by unfold X; positivity
  have he (d : ℕ) (hd : d ≤ n) : f d ≤ 32 * ((n : ℝ) + 1) * X := by
    have hc := hf d hd
    have hd₀ : (0 : ℝ) ≤ d := by positivity
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast hd
    split at hc
    · have hfirst : (2 : ℝ) ^
          (((n : ℝ) - d) * ((d : ℝ) * (d + 1) / 2) - (d : ℝ) ^ 2) ≤ X :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (le_sub_iff_add_le.mpr (quadratic_burnside_fixed_rank_exponent_le hn hd₀))
      have hsecond : (2 : ℝ) ^ (((n : ℝ) - d) * ((d : ℝ) ^ 2 / 4 + d / 2)) ≤ X :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (le_sub_iff_add_le.mpr (quadratic_burnside_small_fixed_exponent_le hn hd₀))
      calc
        _ ≤ 16 * (d + 1 : ℝ) * X + d * X :=
          hc.trans (add_le_add (mul_le_mul_of_nonneg_left hfirst (by positivity))
            (mul_le_mul_of_nonneg_left hsecond hd₀))
        _ = (17 * (d : ℝ) + 16) * X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX
    · have hk : (2 : ℝ) ^ (3 * ((d : ℝ) * (d + 1) / 2)) ≤ X :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (le_sub_iff_add_le.mpr (quadratic_burnside_small_kernel_exponent_le hn hd₀ hdn))
      exact (hc.trans (mul_le_mul_of_nonneg_left hk (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ n by positivity]) hX)
  have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have hcost : 32 * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * n + 10 : ℕ) := by
    calc
      _ ≤ 32 * ((2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (n * 2 + 5 : ℕ) := by rw [pow_add, pow_mul]; norm_num [mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ ∑ _d ∈ range (n + 1), 32 * ((n : ℝ) + 1) * X :=
      sum_le_sum fun d hd => he d (Nat.lt_succ_iff.mp (mem_range.mp hd))
    _ = 32 * ((n : ℝ) + 1) ^ 2 * X := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 : ℝ) ^ (2 * n + 10 : ℕ) * X := mul_le_mul_of_nonneg_right hcost hX
    _ = _ := by
      unfold X A
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring

end Erdos1160

/-- info: 'Erdos1160.sum_quadratic_burnside_bounds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_quadratic_burnside_bounds_le
