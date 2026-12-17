module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cubic Higman increment on binary-light orders -/

public section

namespace Erdos1160

/-- A sufficiently large gap yields a cubic increment even with a small binary exponent. -/
theorem higmanExponent_add_cubic_gap_ge (a t : ℕ) (ht : 10 ≤ t) :
    (t : ℝ) ^ 3 / 27 ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  have ht10 : 0 ≤ (t : ℝ) - 10 := sub_nonneg.mpr (by exact_mod_cast ht)
  have ht2 : 0 ≤ (t : ℝ) - 2 := by linarith
  have hexp : higmanExponent (a + 1 + t) - higmanExponent (a + 1) - (t : ℝ) ^ 3 / 27 =
      2 / 27 * (t : ℝ) * (3 * a ^ 2 + 3 * a * ((t : ℝ) - 2) +
        ((t : ℝ) - 10) * (t + 4) / 2 + 14) := by
    simp only [higmanExponent, Nat.cast_add, Nat.cast_one]
    ring
  rw [← sub_nonneg, hexp]
  positivity

/-- The variable odd-part counting exponent fits the cubic budget on the binary-light range. -/
theorem variable_odd_binary_light_cost_le_gap {a q s t : ℕ}
    (ha : a ≤ t) (ht : 256 ≤ t) (hq : 128 * q ≤ t ^ 2) (hs : s ^ 2 ≤ t) :
    ((a + a * q + q * s ^ 2 + a ^ 2 + a * (s + 2) : ℕ) : ℝ) + 2 * ((a + 1 + t : ℕ) : ℝ) ≤
      higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  have haR : (a : ℝ) ≤ t := by exact_mod_cast ha
  have htR : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have hqR : 128 * (q : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hq
  have hsR : (s : ℝ) ^ 2 ≤ t := by exact_mod_cast hs
  have hsT : s ≤ t := by
    have hs₂ : s ≤ s ^ 2 := by
      cases s with
      | zero => simp
      | succ s =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact hs₂.trans hs
  have hsTR : (s : ℝ) ≤ t := by exact_mod_cast hsT
  have hproducts : (a : ℝ) * q + (q : ℝ) * (s : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 / 64 := by
    have haQ := mul_le_mul_of_nonneg_right haR (show (0 : ℝ) ≤ q by positivity)
    have hsQ := mul_le_mul_of_nonneg_left hsR (show (0 : ℝ) ≤ q by positivity)
    have hqT := mul_le_mul_of_nonneg_right hqR (show (0 : ℝ) ≤ t by positivity)
    nlinarith only [haQ, hsQ, hqT]
  have hlinear : (a : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * ((s : ℝ) + 2) +
      2 * ((a : ℝ) + 1 + t) ≤ 3 * (t : ℝ) ^ 2 := by
    have haSquare := mul_le_mul haR haR (show (0 : ℝ) ≤ a by positivity) (show (0 : ℝ) ≤ t by positivity)
    have hsa := mul_le_mul haR (show (s : ℝ) + 2 ≤ t + 2 by linarith only [hsTR])
      (show (0 : ℝ) ≤ (s : ℝ) + 2 by positivity) (show (0 : ℝ) ≤ t by positivity)
    have hquad := mul_nonneg (show 0 ≤ (t : ℝ) - 8 by linarith only [htR])
      (show (0 : ℝ) ≤ t by positivity)
    nlinarith only [haR, haSquare, hsa, hquad, htR]
  have hscaled := mul_le_mul_of_nonneg_right htR (sq_nonneg (t : ℝ))
  have hcost : ((a + a * q + q * s ^ 2 + a ^ 2 + a * (s + 2) : ℕ) : ℝ) +
      2 * ((a + 1 + t : ℕ) : ℝ) ≤ (t : ℝ) ^ 3 / 27 := by
    push_cast
    nlinarith only [hproducts, hlinear, hscaled, show (0 : ℝ) ≤ (t : ℝ) ^ 3 by positivity]
  exact hcost.trans (higmanExponent_add_cubic_gap_ge a t (by omega))

end Erdos1160

/-- info: 'Erdos1160.variable_odd_binary_light_cost_le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.variable_odd_binary_light_cost_le_gap
