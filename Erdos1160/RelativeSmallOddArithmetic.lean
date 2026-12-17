module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponent allowances for small odd parts and marked Sylow restrictions
-/

@[expose] public section

namespace Erdos1160

/-- For an odd part at most a third of the binary exponent, the savings
from reducing the kernel exponent pay for the quotient tuple, the marked
Sylow map, the relative actions, the binary exponent index, and the
sum over orders. -/
theorem relative_small_odd_overhead_le {a u q s t : ℝ}
    (ha : 8192 ≤ a) (hu : 0 ≤ u) (huq : u ≤ q) (hqa : 3 * q ≤ a)
    (hs : 165 ≤ s) (hsq : 128 * (s + 1) ≤ q) (hst : s ≤ t) :
    (u + s + 1) * q * (s + 1) + a * u + (a - u) ^ 2 * s / 5 +
      2 * a * s + a + 2 * (a + t + 1) ≤ 2 / 9 * a ^ 2 * t := by
  have ha0 : 0 ≤ a := by linarith
  have hq0 : 0 ≤ q := hu.trans huq
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hs1 : 0 ≤ s + 1 := by positivity
  have hcut : q ≤ a / 3 := by linarith
  have huA : u ≤ a / 3 := huq.trans hcut
  have hsum1 : u * q * (s + 1) ≤ a * u * (s + 1) / 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcut hu) hs1]
  have hqSquare : q ^ 2 ≤ a ^ 2 / 9 := by
    nlinarith only [mul_le_mul hcut hcut hq0 (by positivity : 0 ≤ a / 3)]
  have hsum2 : q * (s + 1) ^ 2 ≤ a ^ 2 * (s + 1) / 1152 := by
    have h₁ : s + 1 ≤ q / 128 := by linarith
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hq0) hs1
    have h₃ := mul_le_mul_of_nonneg_right hqSquare hs1
    nlinarith only [h₂, h₃]
  have hkernel : (a - u) ^ 2 / 5 ≤ a ^ 2 / 5 - a * u / 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left huA hu]
  have hmark : a * u ≤ a ^ 2 / 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left huA ha0]
  have hbits1 : 4 * a ^ 2 / 9 ≤ a ^ 2 * s / 300 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (4 : ℝ) / 9 ≤ s / 300 by linarith)
      (sq_nonneg a)]
  have hbits2 : a ^ 2 * (s + 1) / 1152 ≤ a ^ 2 * s / 1000 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (s + 1) / 1152 ≤ s / 1000 by linarith)
      (sq_nonneg a)]
  have hbits3 : 2 * a * s + a ≤ a ^ 2 * s / 2000 := by
    have h₁ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ s by linarith) ha0
    have h₂ := mul_nonneg (show 0 ≤ a - 6000 by linarith) (mul_nonneg ha0 hs0)
    nlinarith only [h₁, h₂]
  have hsubtotal : (u + s + 1) * q * (s + 1) + a * u + (a - u) ^ 2 * s / 5 +
      2 * a * s + a ≤ 21 / 100 * a ^ 2 * s := by
    have hpositive : 0 ≤ a ^ 2 * s := mul_nonneg (sq_nonneg a) hs0
    nlinarith only [hsum1, hsum2, mul_le_mul_of_nonneg_right hkernel hs0, hmark,
      hbits1, hbits2, hbits3, hpositive]
  have hm : 2 * (a + t + 1) ≤ a ^ 2 * t / 1000 := by
    have h₁ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ t by linarith) ha0
    have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a by linarith) ht0
    have h₃ := mul_nonneg (show 0 ≤ a - 4000 by linarith) (mul_nonneg ha0 ht0)
    nlinarith only [h₁, h₂, h₃, show (1 : ℝ) ≤ t by linarith]
  have hprod := mul_le_mul_of_nonneg_left hst (sq_nonneg a)
  have hpositive : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg a) ht0
  nlinarith only [hsubtotal, hm, hprod, hpositive]

/-- A gap of at least five exponents gains at least the quadratic leading
term of the Higman increment. -/
theorem higmanExponent_add_relative_gap_ge (a t : ℕ) (ht : 5 ≤ t) :
    2 / 9 * (a : ℝ) ^ 2 * t ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  have ht5 : 0 ≤ (t : ℝ) - 5 := sub_nonneg.mpr (by exact_mod_cast ht)
  have ht2 : 0 ≤ (t : ℝ) - 2 := by nlinarith
  have he : higmanExponent (a + 1 + t) - higmanExponent (a + 1) - 2 / 9 * (a : ℝ) ^ 2 * t =
      2 / 27 * (t : ℝ) * (3 * a * ((t : ℝ) - 2) + ((t : ℝ) - 5) * (t + 2) + 4) := by
    simp only [higmanExponent, Nat.cast_add, Nat.cast_one]
    ring
  have hnonneg : 0 ≤ (2 / 27 : ℝ) * t * (3 * a * ((t : ℝ) - 2) +
      ((t : ℝ) - 5) * (t + 2) + 4) := by positivity
  exact sub_nonneg.mp (he ▸ hnonneg)

end Erdos1160
