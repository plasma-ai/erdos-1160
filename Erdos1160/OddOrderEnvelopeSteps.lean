module

public import Erdos1160.OddOrderPolynomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increment and weight bounds for the odd-order extension envelope

The polynomial increments pay for the extension costs with
`3 * x / 2` left over. The associated inverse-power weights
sum to less than one over odd orders and positive exponents.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The increase in the envelope when the logarithmic 3-part increases by `x`. -/
theorem oddOrderEnvelope_three_step {U V x : ℝ} (hx : 0 ≤ x) :
    3 / 2 * x +
      x * U * (x + U) / (2 * oddOrderLogThreeLower ^ 2) +
      x ^ 2 * V / (oddOrderLogThreeLower * oddOrderLogFiveLower) ≤
        oddOrderEnvelope (U + x) V - oddOrderEnvelope U V := by
  rw [← sub_nonneg]
  have heq : oddOrderEnvelope (U + x) V - oddOrderEnvelope U V -
      (3 / 2 * x +
        x * U * (x + U) / (2 * oddOrderLogThreeLower ^ 2) +
        x ^ 2 * V / (oddOrderLogThreeLower * oddOrderLogFiveLower)) =
      x / 6 * (x / oddOrderLogThreeLower - 3 * V / oddOrderLogFiveLower) ^ 2 := by
    unfold oddOrderEnvelope oddOrderLogThreeLower oddOrderLogFiveLower
    ring
  rw [heq]
  positivity

/-- The increase in the envelope when another prime contributes logarithmic mass `x`.
The previous mass at that prime is `y`, and the other non-3 primes have mass `z`. -/
theorem oddOrderEnvelope_other_step {U x y z : ℝ} (hU : 0 ≤ U) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 / 2 * x + x * y * (x + y) / (2 * oddOrderLogFiveLower ^ 2) +
      x ^ 2 * z / oddOrderLogFiveLower ^ 2 +
      x ^ 2 * U / (oddOrderLogThreeLower * oddOrderLogFiveLower) ≤
        oddOrderEnvelope U (y + z + x) - oddOrderEnvelope U (y + z) := by
  rw [← sub_nonneg]
  have hcoef : 0 ≤ 3 / (2 * oddOrderLogFiveLower ^ 2) -
      1 / (oddOrderLogThreeLower * oddOrderLogFiveLower) := by
    norm_num [oddOrderLogThreeLower, oddOrderLogFiveLower]
  have hM : 0 < oddOrderLogFiveLower := by norm_num [oddOrderLogFiveLower]
  have heq : oddOrderEnvelope U (y + z + x) - oddOrderEnvelope U (y + z) -
      (3 / 2 * x + x * y * (x + y) / (2 * oddOrderLogFiveLower ^ 2) +
        x ^ 2 * z / oddOrderLogFiveLower ^ 2 +
        x ^ 2 * U / (oddOrderLogThreeLower * oddOrderLogFiveLower)) =
      (x ^ 3 / 24 + x * (2 * z - x) ^ 2 / 8 + x * y * z) / oddOrderLogFiveLower ^ 2 +
      (3 / (2 * oddOrderLogFiveLower ^ 2) -
        1 / (oddOrderLogThreeLower * oddOrderLogFiveLower)) * U * x ^ 2 +
      3 * U * x * (y + z) / oddOrderLogFiveLower ^ 2 := by
    unfold oddOrderEnvelope oddOrderLogThreeLower oddOrderLogFiveLower
    ring
  rw [heq]
  positivity

/-- The weight `p ^ (-3/2)` used to sum extension branches. -/
noncomputable def oddExtensionWeight (p : ℕ) : ℝ := 1 / (Real.sqrt p) ^ 3

/-- The weight to the `r`th power is the exponential saving from the
linear potential increment on mass `r * log₂ p`. -/
theorem oddExtensionWeight_pow_eq_rpow (p r : ℕ) :
    oddExtensionWeight p ^ r = (p : ℝ) ^ (-(3 / 2 : ℝ) * r) := by
  have hcube : (Real.sqrt (p : ℝ)) ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [oddExtensionWeight, hcube, one_div, ← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]

private theorem oddExtensionWeight_le_fifth {p : ℕ} (hp : 3 ≤ p) :
    oddExtensionWeight p ≤ 1 / 5 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : (5 / 3 : ℝ) ≤ Real.sqrt p :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ht : 5 ≤ (Real.sqrt (p : ℝ)) ^ 3 := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
    calc
      5 = (3 : ℝ) * (5 / 3) := by norm_num
      _ ≤ _ := mul_le_mul hp' hs (by norm_num) (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht

private theorem oddExtensionWeight_le_sqrt_difference (p : ℕ) (hp : 0 < p) :
    oddExtensionWeight (p + 2) ≤ (1 : ℝ) / Real.sqrt p - 1 / Real.sqrt (p + 2) := by
  unfold oddExtensionWeight
  push_cast
  let s := Real.sqrt (p : ℝ)
  let t := Real.sqrt ((p : ℝ) + 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hproduct : (t - s) * (t + s) = 2 := by
    have hs_sq : s ^ 2 = p := Real.sq_sqrt (by positivity)
    have ht_sq : t ^ 2 = p + 2 := Real.sq_sqrt (by positivity)
    nlinarith only [hs_sq, ht_sq]
  have hwhich : t + s ≤ 2 * t := by linarith
  have hfirst := mul_le_mul_of_nonneg_left hwhich (sub_nonneg.mpr hst)
  rw [hproduct, show (t - s) * (2 * t) = 2 * ((t - s) * t) by ring] at hfirst
  have hsecond : 1 ≤ (t - s) * t := by linarith
  have hthird := mul_le_mul_of_nonneg_right hsecond ht.le
  change 1 / t ^ 3 ≤ 1 / s - 1 / t
  rw [div_sub_div _ _ hs.ne' ht.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hbound : s ≤ (t - s) * t ^ 2 := by nlinarith only [hthird, hst]
  calc
    1 * (s * t) ≤ ((t - s) * t ^ 2) * t := by simpa using mul_le_mul_of_nonneg_right hbound ht.le
    _ = (1 * t - s * 1) * t ^ 3 := by ring

private theorem sum_oddExtensionWeight_le (n : ℕ) :
    ∑ i ∈ range n, oddExtensionWeight (2 * i + 3) ≤ 39 / 50 := by
  have hsum (k : ℕ) : ∑ i ∈ range (k + 1), oddExtensionWeight (2 * i + 3) ≤
      oddExtensionWeight 3 + 1 / Real.sqrt 3 - 1 / Real.sqrt (2 * k + 3) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      have hnext := oddExtensionWeight_le_sqrt_difference (2 * k + 3) (by omega)
      have heq : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
      rw [← heq] at hnext
      push_cast at hnext
      have heqr : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 3 = 2 * k + 3 + 2 := by push_cast; ring
      rw [← heqr] at hnext
      linarith only [ih, hnext]
  cases n with
  | zero => norm_num
  | succ n =>
    have hthree := oddExtensionWeight_le_fifth (p := 3) (by decide)
    have hs : (50 / 29 : ℝ) ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hi : (1 : ℝ) / Real.sqrt 3 ≤ 29 / 50 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have htail : (0 : ℝ) ≤ 1 / Real.sqrt (2 * n + 3) := by positivity
    linarith only [hsum n, hthree, hi, htail]

private theorem sum_powers_le_five_fourths_mul {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1 / 5)
    (n : ℕ) : ∑ i ∈ range n, a ^ (i + 1) ≤ 5 / 4 * a := by
  have heq (k : ℕ) : (1 - a) * (∑ i ∈ range k, a ^ (i + 1)) = a - a ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ a (k + 1)]
      ring
  have hpos : 0 < 1 - a := by linarith
  apply le_of_mul_le_mul_left _ hpos
  rw [heq]
  calc
    _ ≤ a := sub_le_self _ (by positivity)
    _ = (4 / 5 : ℝ) * (5 / 4 * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The weights over odd candidates above one and positive exponents fit `39 / 40`. -/
theorem sum_oddExtensionWeight_pow_le (n e : ℕ) :
    ∑ i ∈ range n, ∑ r ∈ range e, oddExtensionWeight (2 * i + 3) ^ (r + 1) ≤ 39 / 40 := by
  calc
    _ ≤ ∑ i ∈ range n, 5 / 4 * oddExtensionWeight (2 * i + 3) := by
      apply sum_le_sum
      intro i _
      have hw : 0 ≤ oddExtensionWeight (2 * i + 3) := by unfold oddExtensionWeight; positivity
      exact sum_powers_le_five_fourths_mul hw (oddExtensionWeight_le_fifth (by omega)) e
    _ = 5 / 4 * ∑ i ∈ range n, oddExtensionWeight (2 * i + 3) := (mul_sum _ _ _).symm
    _ ≤ 5 / 4 * (39 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_oddExtensionWeight_le n) (by norm_num)
    _ = _ := by norm_num

/-- Summing over all odd candidates above one and positive exponents costs less than one. -/
theorem sum_oddExtensionWeight_pow_lt_one (n e : ℕ) :
    ∑ i ∈ range n, ∑ r ∈ range e, oddExtensionWeight (2 * i + 3) ^ (r + 1) < 1 :=
  (sum_oddExtensionWeight_pow_le n e).trans_lt (by norm_num)

end Erdos1160

/-- info: 'Erdos1160.oddOrderEnvelope_three_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddOrderEnvelope_three_step

/-- info: 'Erdos1160.oddOrderEnvelope_other_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddOrderEnvelope_other_step

/-- info: 'Erdos1160.oddExtensionWeight_pow_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddExtensionWeight_pow_eq_rpow

/-- info: 'Erdos1160.sum_oddExtensionWeight_pow_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_oddExtensionWeight_pow_lt_one
