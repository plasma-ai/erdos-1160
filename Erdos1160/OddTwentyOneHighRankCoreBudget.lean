module

public import Erdos1160.Hypotheses

import Erdos1160.HigmanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eventual allowance for higher-rank cores at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- The uniform real weight uses the high-rank binary count and the
full section data for a quotient of order at most `2 ^ 23`. -/
noncomputable def oddTwentyOneHighRankCoreWeight (a : ℕ) : ℝ :=
  5 / 72 * (a : ℝ) ^ 3 + 2 ^ 23 * (a : ℝ) ^ 2 + (2 ^ 46 + 3) * a + 1325

private theorem high_rank_odd_twenty_one_higman_gap {m a : ℕ}
    (hm : 2 ^ 31 ≤ m) (ha : a ≤ m) :
    oddTwentyOneHighRankCoreWeight a + 2 * (m : ℝ) ≤ higmanExponent m := by
  let M : ℝ := m
  let A : ℝ := a
  let B : ℝ := 2 ^ 23
  have hM : (2147483648 : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast (show (2147483648 : ℕ) ≤ m from hm)
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hAM : A ≤ M := by
    dsimp only [A, M]
    exact_mod_cast ha
  have hA2 := pow_le_pow_left₀ hA0 hAM 2
  have hA3 := pow_le_pow_left₀ hA0 hAM 3
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ^ 2 + 5 ≤ B / 128 * M := by
    have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ B / 128 by positivity)
    norm_num [B] at h ⊢
    linarith only [h]
  have hHuge : 216 * (B + B / 128 + 3) ≤ M := by
    dsimp only [B]
    norm_num
    linarith only [hM]
  have hM2 : 1327 ≤ M ^ 2 := by
    nlinarith only [hM, mul_nonneg (sub_nonneg.mpr hM) hM0]
  have hquad := mul_le_mul_of_nonneg_left hA2 hB0
  have hlin := mul_le_mul_of_nonneg_left hAM
    (show 0 ≤ B ^ 2 + 3 by positivity)
  have hBpow : (2 : ℝ) ^ 46 = B ^ 2 := by
    dsimp only [B]
    rw [← pow_mul]
  have hmain : 2 / 27 * M ^ 3 - 4 / 9 * M ^ 2 + 2 / 9 * M - 2 ≥
      5 / 72 * M ^ 3 + B * M ^ 2 + (B ^ 2 + 5) * M + 1325 := by
    have hl := mul_le_mul_of_nonneg_right hB2 hM0
    have hc := mul_le_mul_of_nonneg_right hHuge (sq_nonneg M)
    nlinarith only [hl, hc, hM0, hM2]
  calc
    _ ≤ 5 / 72 * M ^ 3 + B * M ^ 2 + (B ^ 2 + 5) * M + 1325 := by
      unfold oddTwentyOneHighRankCoreWeight
      rw [hBpow]
      change 5 / 72 * A ^ 3 + B * A ^ 2 + (B ^ 2 + 3) * A + 1325 + 2 * M ≤ _
      nlinarith only [hA3, hquad, hlin]
    _ ≤ _ := hmain

/-- The full section bound for high-rank binary cores is absorbed by
Higman's cubic for every exponent from `2 ^ 31`. -/
theorem mul_odd_twenty_one_high_rank_core_count_le {a m L N : ℕ}
    (hm : 2 ^ 31 ≤ m) (ha : a ≤ m) (hL : L ≤ 2 ^ m)
    (hcount : (N : ℝ) ≤ (2 : ℝ) ^ oddTwentyOneHighRankCoreWeight a) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have hLR : (L : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hL
  have h := calc
    (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (N : ℝ) ≤
        (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ oddTwentyOneHighRankCoreWeight a := by gcongr
    _ = (2 : ℝ) ^ (oddTwentyOneHighRankCoreWeight a + 2 * (m : ℝ)) := by
      repeat rw [← Real.rpow_add two_pos]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ higmanExponent m :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (high_rank_odd_twenty_one_higman_gap hm ha)
    _ ≤ (g (2 ^ m) : ℝ) := higman_lower_bound (by omega)
  simp only [Real.rpow_natCast] at h
  exact_mod_cast h

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_high_rank_core_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_high_rank_core_count_le
