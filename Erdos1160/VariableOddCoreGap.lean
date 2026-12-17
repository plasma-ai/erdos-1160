module

public import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Linarith

/-!
# Paying for the marked quotient when the odd part varies
-/

@[expose] public section

namespace Erdos1160

/-- The marked quotient cost and the sum over orders fit the relative Higman
gap when the binary exponent is at least the excess exponent. -/
theorem variable_odd_binary_heavy_cost_le_gap {a q s t : ℕ}
    (ha : 256 ≤ a) (ht : 165 ≤ t) (hta : t ≤ a) (hs : s ^ 2 ≤ a)
    (hq : 64 * q ≤ a * t) :
    ((a + a * q + q * s ^ 2 + a ^ 2 + a * (s + 2) : ℕ) : ℝ) +
      2 * ((a + 1 + t : ℕ) : ℝ) ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
  have hsa : s ≤ a := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans hs
  have hc : 9 * (a + a * q + q * s ^ 2 + a ^ 2 + a * (s + 2) + 2 * (a + 1 + t)) ≤
      2 * a ^ 2 * t := by
    nlinarith only [ha, hta, Nat.mul_le_mul_left q hs, Nat.mul_le_mul_left a hsa,
      Nat.mul_le_mul_left a hq, Nat.mul_le_mul_left a ha, Nat.mul_le_mul_left (a ^ 2) ht]
  push_cast
  have hr : (9 : ℝ) * ((a : ℝ) + a * q + q * s ^ 2 + a ^ 2 + a * (s + 2) +
      2 * (a + 1 + t)) ≤ 2 * a ^ 2 * t := by exact_mod_cast hc
  linarith only [hr]

end Erdos1160

/-- info: 'Erdos1160.variable_odd_binary_heavy_cost_le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.variable_odd_binary_heavy_cost_le_gap
