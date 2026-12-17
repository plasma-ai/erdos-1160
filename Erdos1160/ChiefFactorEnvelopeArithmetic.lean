module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the chief-factor envelope with Higman's exponent
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem chiefFactorPolynomial_le_at_zero {m a : ℝ}
    (hm : 30 ≤ m) (ha₀ : 0 ≤ a) (ha : a ≤ 2 * m / 3) :
    a ^ 3 / 6 + (m - a) ^ 3 / 15 + 4 * m ^ 2 / 3 + 2 * a * m / 3 ≤
      m ^ 3 / 15 + 4 * m ^ 2 / 3 := by
  have hm₀ : 0 ≤ m := by linarith only [hm]
  have h₁ := mul_nonneg (mul_nonneg ha₀ hm₀) (sub_nonneg.mpr hm)
  have h₂ := mul_nonneg (mul_nonneg ha₀ (sub_nonneg.mpr ha))
    (show 0 ≤ a / 10 + 4 * m / 15 by positivity)
  nlinarith only [h₁, h₂]

private theorem chiefFactorZeroPolynomial_add_overhead_le {m : ℝ} (hm : 256 ≤ m) :
    m ^ 3 / 15 + 4 * m ^ 2 / 3 + 2 * m + 6 ≤
      2 * m ^ 3 / 27 - 4 * m ^ 2 / 9 + 2 * m / 9 - 2 := by
  have hm₀ : 0 ≤ m := by linarith only [hm]
  have h₁ := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)
  have h₂ := mul_nonneg hm₀ (sub_nonneg.mpr hm)
  nlinarith only [h₁, h₂, hm]

/-- If the binary exponent is at most two thirds of the total exponent,
the real chief-factor estimate leaves room for the divisor and per-order
charges in Higman's lower bound. -/
theorem chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent {m a : ℕ}
    (hm : 256 ≤ m) (ha : 3 * a ≤ 2 * m) :
    (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 * (m : ℝ) ^ 2 / 3 +
      2 * (a : ℝ) * m / 3 + 2 * (m : ℝ) + 6 ≤ higmanExponent m := by
  have hm' : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' : (3 : ℝ) * a ≤ 2 * (m : ℝ) := by exact_mod_cast ha
  have h₀ := chiefFactorPolynomial_le_at_zero (m := m) (a := a)
    (by linarith only [hm']) (by positivity) (by linarith only [ha'])
  have h₁ := chiefFactorZeroPolynomial_add_overhead_le hm'
  unfold higmanExponent
  nlinarith only [h₀, h₁]

private theorem chiefFactorPolynomial_le_at_zero_of_wide {m a : ℝ}
    (hm : 109 ≤ m) (ha₀ : 0 ≤ a) (ha : a ≤ 5 * m / 7) :
    a ^ 3 / 6 + (m - a) ^ 3 / 15 + 4 * m ^ 2 / 3 + 2 * a * m / 3 ≤
      m ^ 3 / 15 + 4 * m ^ 2 / 3 := by
  have hm₀ : 0 ≤ m := by linarith only [hm]
  have h₁ := mul_nonneg (mul_nonneg ha₀ hm₀)
    (show 0 ≤ 9 * m - 980 by linarith only [hm])
  have h₂ := mul_nonneg (mul_nonneg ha₀ (sub_nonneg.mpr ha))
    (show 0 ≤ a / 10 + 19 * m / 70 by positivity)
  nlinarith only [h₁, h₂]

/-- The chief-factor estimate also pays the same charges when the binary
exponent is at most five sevenths of the total exponent. -/
theorem chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent_of_wide {m a : ℕ}
    (hm : 256 ≤ m) (ha : 7 * a ≤ 5 * m) :
    (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 * (m : ℝ) ^ 2 / 3 +
      2 * (a : ℝ) * m / 3 + 2 * (m : ℝ) + 6 ≤ higmanExponent m := by
  have hm' : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' : (7 : ℝ) * a ≤ 5 * (m : ℝ) := by exact_mod_cast ha
  have h₀ := chiefFactorPolynomial_le_at_zero_of_wide (m := m) (a := a)
    (by linarith only [hm']) (by positivity) (by linarith only [ha'])
  have h₁ := chiefFactorZeroPolynomial_add_overhead_le hm'
  unfold higmanExponent
  nlinarith only [h₀, h₁]

end Erdos1160

/-- info: 'Erdos1160.chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent

/-- info: 'Erdos1160.chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent_of_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelopePolynomial_add_overhead_le_higmanExponent_of_wide
