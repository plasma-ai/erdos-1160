module

public import Erdos1160.DyadicPowers
import Mathlib.Tactic.Linarith

/-!
# Effective power bounds from the truncated quarter-bit table

The table covers the exponents from 55 through 255. The effective
power bound covers all higher exponents.
-/

@[expose] public section

namespace Erdos1160

private theorem twoGroupBound_higman_check :
    ∀ n < 256, 55 ≤ n →
      27 * twoGroupBound n + 4 * (12 * (n + 1) ^ 2 + 21 * n + 48) ≤
        8 * (n + 1) ^ 3 := by
  decide +kernel

/-- The quarter-bit exponent is below the effective Higman exponent
throughout the part of the truncated table used by the bridge. -/
theorem twoGroupBound_quarter_le_higman_sub_of_truncated_range {n : ℕ}
    (hn : 55 ≤ n) (hnt : n < 256) :
    (twoGroupBound n : ℝ) / 4 ≤ higmanExponent (n + 1) - n := by
  have h : 27 * (twoGroupBound n : ℝ) + 4 * (12 * ((n : ℝ) + 1) ^ 2 + 21 * n + 48) ≤
      8 * ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast twoGroupBound_higman_check n hnt hn
  unfold higmanExponent
  push_cast
  nlinarith only [h]

/-- The table supplies an effective power upper bound at all exponents from
55 onward when the effective bound starts at 256 with constant at most 16. -/
theorem powerUpperBound_56_16_of_truncated_table {C : ℕ}
    (hU : TwoGroupCountsBelow 256) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) :
    PowerUpperBound 56 16 := by
  intro n hn
  by_cases heff : 257 ≤ n + 1
  · exact (hpower n heff).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))
  · have hlo : 55 ≤ n := by omega
    have hhi : n < 256 := by omega
    have hpow : (g (2 ^ n) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (twoGroupBound n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hU n (by omega) (by omega) hhi
    have hroot : (g (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ ((twoGroupBound n : ℝ) / 4) := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simpa only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hpow
    exact hroot.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (twoGroupBound_quarter_le_higman_sub_of_truncated_range hlo hhi)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_56_16_of_truncated_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_16_of_truncated_table
