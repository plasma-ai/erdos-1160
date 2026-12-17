module

public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Data.Nat.Sqrt

/-! # An explicit pointwise cutoff for a bounded odd quotient -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Six additional powers of two pay for the square of the binary exponent,
the linear cost of the odd part, and a quotient catalogue of at most `2^B` entries. -/
theorem weighted_g_le_g_two_pow_of_quotient_bits {a q m B : ℕ}
    (hsize : 2 ^ a * q ≤ 2 ^ m) (hq : 33 ≤ q) (hm : 25023 ≤ m)
    (hcost : 9 * (q + B.sqrt + 3) + 6 ≤ m)
    (hcount : g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (B + a ^ 2 + q * a)) :
    16 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let k := m - 6
  let s := B.sqrt + 1
  have hmk : k + 6 = m := by dsimp [k]; omega
  have hak : a ≤ k := by
    have hpow : 2 ^ (a + 5) < 2 ^ m := calc
      _ = 2 ^ a * 32 := by rw [pow_add]; norm_num
      _ < 2 ^ a * q := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos a)
      _ ≤ _ := hsize
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
    omega
  have hcap : 9 * (q + s + 2) ≤ k := by dsimp [s]; omega
  have hbits : B ≤ s * k :=
    (Nat.lt_succ_sqrt B).le.trans (Nat.mul_le_mul_left s (by omega))
  have hpower := powerUpperBound_finite_6144_endpoint k (by omega : 25018 ≤ k + 1)
  have hdyadic : (g (2 ^ k) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (k + 1) + 4) := by
    calc
      _ ≤ 9 * (2 : ℝ) ^ (higmanExponent (k + 1) - k) := hpower
      _ ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ higmanExponent (k + 1) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp))
          (by positivity) (by positivity)
        norm_num [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_comm]
  have hcount' : g (2 ^ a * q) ≤ g (2 ^ k) * 2 ^ (B + k ^ 2 + q * k) := by
    refine hcount.trans (Nat.mul_le_mul (g_pow_mono hak) (Nat.pow_le_pow_right Nat.two_pos ?_))
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left hak _) _)
      (Nat.mul_le_mul_left _ hak)
  have hgap := higmanExponent_add_relative_gap_ge k 5 (by decide)
  rw [show k + 1 + 5 = m by omega] at hgap
  have hcostR : (B : ℝ) + (k : ℝ) ^ 2 + q * k + m + 8 ≤
      2 / 9 * (k : ℝ) ^ 2 * 5 := by
    have h₁ : (B : ℝ) ≤ s * (k : ℝ) := by exact_mod_cast hbits
    have h₂ : 9 * ((q : ℝ) + s + 2) ≤ k := by exact_mod_cast hcap
    have h₃ : (k : ℝ) + 6 = m := by exact_mod_cast hmk
    have h₄ : (14 : ℝ) ≤ k := by exact_mod_cast (show 14 ≤ k by omega)
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) k), h₃, h₄]
  have hreal : (2 : ℝ) ^ ((m : ℝ) + 4) * (g (2 ^ a * q) : ℝ) ≤ g (2 ^ m) := calc
    _ ≤ (2 : ℝ) ^ ((m : ℝ) + 4) *
        ((g (2 ^ k) : ℝ) * (2 : ℝ) ^ (B + k ^ 2 + q * k : ℕ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcount') (by positivity)
    _ ≤ (2 : ℝ) ^ ((m : ℝ) + 4) * ((2 : ℝ) ^ (higmanExponent (k + 1) + 4) *
        (2 : ℝ) ^ (B + k ^ 2 + q * k : ℕ)) := by gcongr
    _ = (2 : ℝ) ^ ((m : ℝ) + 4 + (higmanExponent (k + 1) + 4) +
        (B + (k : ℝ) ^ 2 + q * k)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      push_cast
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ higmanExponent m :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap, hcostR])
    _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, show (4 : ℝ) = (4 : ℕ) by norm_num,
    Real.rpow_natCast, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, mul_comm ((2 : ℝ) ^ m)] at hreal
  exact_mod_cast hreal

end Erdos1160

/-- info: 'Erdos1160.weighted_g_le_g_two_pow_of_quotient_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_g_le_g_two_pow_of_quotient_bits
