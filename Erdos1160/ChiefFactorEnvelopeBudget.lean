module

public import Erdos1160.ChiefFactorEnvelopeArithmetic
public import Erdos1160.ChiefFactorWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Ring

/-!
# Applying the chief-factor envelope polynomial budget
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem chiefFactorEnvelope_mul_pow_le_higman_of_exponent_bound {m n : ℕ}
    (hpos : (0 : ℝ) < chiefFactorEnvelope n)
    (hsum : Real.logb 2 (chiefFactorEnvelope n) + 2 * (m : ℝ) + 6 ≤ higmanExponent m) :
    (2 : ℝ) ^ (2 * m + 6) * chiefFactorEnvelope n ≤ (2 : ℝ) ^ higmanExponent m := by
  calc
    _ = (2 : ℝ) ^ ((2 * m + 6 : ℕ) : ℝ) * (2 : ℝ) ^ Real.logb 2 (chiefFactorEnvelope n) := by
      rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos]
    _ = (2 : ℝ) ^ (Real.logb 2 (chiefFactorEnvelope n) + 2 * (m : ℝ) + 6) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      hsum

/-- A logarithmic bound on the chief-factor envelope gives the weighted
count bound after the divisor and per-order charges. -/
theorem chiefFactorEnvelope_mul_pow_le_higman_of_log_bound {m a n : ℕ}
    (hm : 256 ≤ m) (ha : 3 * a ≤ 2 * m) (hpos : (0 : ℝ) < chiefFactorEnvelope n)
    (hlog : Real.logb 2 (chiefFactorEnvelope n) ≤
      (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 * (m : ℝ) ^ 2 / 3 +
        2 * (a : ℝ) * m / 3) :
    (2 : ℝ) ^ (2 * m + 6) * chiefFactorEnvelope n ≤ (2 : ℝ) ^ higmanExponent m := by
  have h := chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent hm ha
  exact chiefFactorEnvelope_mul_pow_le_higman_of_exponent_bound hpos
    ((add_le_add (add_le_add hlog (le_refl _)) (le_refl _)).trans h)

/-- The same weighted count estimate holds throughout the wider light range. -/
theorem chiefFactorEnvelope_mul_pow_le_higman_of_log_bound_wide {m a n : ℕ}
    (hm : 256 ≤ m) (ha : 7 * a ≤ 5 * m) (hpos : (0 : ℝ) < chiefFactorEnvelope n)
    (hlog : Real.logb 2 (chiefFactorEnvelope n) ≤
      (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 * (m : ℝ) ^ 2 / 3 +
        2 * (a : ℝ) * m / 3) :
    (2 : ℝ) ^ (2 * m + 6) * chiefFactorEnvelope n ≤ (2 : ℝ) ^ higmanExponent m := by
  have h := chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent_of_wide hm ha
  exact chiefFactorEnvelope_mul_pow_le_higman_of_exponent_bound hpos
    ((add_le_add (add_le_add hlog (le_refl _)) (le_refl _)).trans h)

end Erdos1160

/-- info: 'Erdos1160.chiefFactorEnvelope_mul_pow_le_higman_of_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelope_mul_pow_le_higman_of_log_bound

/-- info: 'Erdos1160.chiefFactorEnvelope_mul_pow_le_higman_of_log_bound_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelope_mul_pow_le_higman_of_log_bound_wide
