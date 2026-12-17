module

public import Erdos1160.HigmanMiddleComparator
public import Erdos1160.Hypotheses

/-!
# Exact checks on the middle Higman comparators

The chosen dimension attains the maximum ordinary Higman ratio in each
middle row. Its exact numerator and denominator can therefore be used
for the upper budgets stated in terms of that ratio.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Cross multiplication confirms the maximizing dimensions from 28 to 48. -/
theorem middle_higman_ratio_max :
    ∀ m < 49, 28 ≤ m → ∀ d < m, 1 ≤ d →
      middleHigmanDenominator m * (∏ i : Fin (m - d), (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) ≤
        middleHigmanNumerator m * (glCard d * glCard (m - d)) := by
  decide +kernel

private def higmanIntegerCeiling (m : ℕ) : ℕ :=
  (2 * m ^ 3 + 6 * m - (12 * m ^ 2 + 54) + 26) / 27

set_option exponentiation.threshold 9000 in
private theorem check_middle_ceiling :
    ∀ m < 49, 28 ≤ m → middleHigmanDenominator m * 2 ^ higmanIntegerCeiling m ≤ middleHigmanNumerator m := by
  decide +kernel

private theorem higmanExponent_le_integerCeiling {m : ℕ} (hm : 28 ≤ m) :
    higmanExponent m ≤ (higmanIntegerCeiling m : ℝ) := by
  have hm' : (28 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 12 * m ^ 2 + 54 ≤ 2 * m ^ 3 + 6 * m := by
    have h : (12 : ℝ) * m ^ 2 + 54 ≤ 2 * m ^ 3 + 6 * m := by
      nlinarith [sq_nonneg ((m : ℝ) - 28), mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 28)
        (sq_nonneg ((m : ℝ) - 28))]
    exact_mod_cast h
  let p := 2 * m ^ 3 + 6 * m - (12 * m ^ 2 + 54)
  have hp : 27 * higmanExponent m = (p : ℝ) := by
    unfold higmanExponent p
    rw [Nat.cast_sub hbase]
    push_cast
    ring
  have hdiv : p ≤ 27 * higmanIntegerCeiling m := by
    change p ≤ 27 * ((p + 26) / 27)
    omega
  have hdiv' : (p : ℝ) ≤ 27 * (higmanIntegerCeiling m : ℝ) := by exact_mod_cast hdiv
  linarith only [hp, hdiv']

/-- The ordinary checked quotient comparator dominates the simpler Higman polynomial. -/
theorem middle_higman_rpow_le_ratio {m : ℕ} (hm : 28 ≤ m) (hm' : m ≤ 48) :
    (middleHigmanDenominator m : ℝ) * (2 : ℝ) ^ higmanExponent m ≤
      (middleHigmanNumerator m : ℝ) := by
  have hceil : (middleHigmanDenominator m : ℝ) * (2 : ℝ) ^ higmanIntegerCeiling m ≤
      (middleHigmanNumerator m : ℝ) := by
    exact_mod_cast check_middle_ceiling m (by omega) hm
  rw [← Real.rpow_natCast] at hceil
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (higmanExponent_le_integerCeiling hm))
    (by positivity)).trans hceil

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.middle_higman_ratio_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.middle_higman_ratio_max

/-- info: 'Erdos1160.Higman.middle_higman_rpow_le_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.middle_higman_rpow_le_ratio
