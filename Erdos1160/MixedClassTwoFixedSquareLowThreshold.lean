module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith

/-!
# Fixed-square lift weights at the lower kernel exponent cutoff
-/

@[expose] public section

namespace Erdos1160

private theorem rank_add_one_le_two_pow {n d : ℕ} (hn : 253 ≤ n) (hrank : 25 * d ≤ 21 * n) :
    d + 1 ≤ 2 ^ (n / 32 + 1) := by
  let k := n / 32
  have hk : 7 ≤ k := by dsimp only [k]; omega
  calc
    d + 1 ≤ 27 * (k + 1) := by dsimp only [k]; omega
    _ ≤ 128 * (k - 5) := by omega
    _ ≤ 128 * 2 ^ (k - 6) := Nat.mul_le_mul_left _ (by
      have hp := Nat.lt_two_pow_self (n := k - 6)
      omega)
    _ = 2 ^ (k + 1) := by rw [show 128 = (2 : ℕ) ^ 7 by decide, ← pow_add, show 7 + (k - 6) = k + 1 by omega]

private def mixedClassTwoFixedSquareLowThresholdExponent (n d : ℕ) : ℕ :=
  (n + d) ^ 2 / 8 + 2 * d + n + 2 + (n / 32 + 1)

private theorem mixed_class_two_fixed_square_low_threshold_exponent_le {n d : ℕ}
    (hn : 253 ≤ n) (hrank : 25 * d ≤ 21 * n) :
    (mixedClassTwoFixedSquareLowThresholdExponent n d : ℝ) + 2 * (n : ℝ) ≤
      higmanExponent (n + 3) - higmanExponent (n + 1) := by
  have hnr : (253 : ℝ) ≤ n := by exact_mod_cast hn
  have hrd : 25 * (d : ℝ) ≤ 21 * (n : ℝ) := by exact_mod_cast hrank
  have hquad : ((n : ℝ) + d) ^ 2 ≤ (46 / 25 * (n : ℝ)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hrd]
  have hfloor : (((n + d) ^ 2 / 8 : ℕ) : ℝ) * 8 ≤ ((n : ℝ) + d) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self ((n + d) ^ 2) 8
  have hlog : ((n / 32 : ℕ) : ℝ) * 32 ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n 32
  have hbudget : (mixedClassTwoFixedSquareLowThresholdExponent n d : ℝ) + 2 * (n : ℝ) ≤
      529 / 1250 * (n : ℝ) ^ 2 + 3769 / 800 * (n : ℝ) + 3 := by
    unfold mixedClassTwoFixedSquareLowThresholdExponent
    push_cast
    nlinarith only [hquad, hfloor, hlog, hrd]
  have hp := mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sub_nonneg.mpr hnr)
  refine hbudget.trans ?_
  unfold higmanExponent
  push_cast
  nlinarith only [hp, hnr]

/-- At kernel exponent 253 and above, the rank bound `25 * d ≤ 21 * n`
leaves an exponent saving of `2 * n` in the fixed-square lift weight. -/
theorem mixed_class_two_fixed_square_lift_weight_253_le {n d s : ℕ} (hn : 253 ≤ n)
    (hrank : 25 * d ≤ 21 * n) (hs : s ≤ d) :
    ((((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) := by
  have hrot : (3 ^ s - 1) / 2 ≤ (2 : ℕ) ^ (2 * d) := by
    rw [pow_mul]
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 3) hs).trans
        (Nat.pow_le_pow_left (by decide : 3 ≤ (2 : ℕ) ^ 2) d))
  have hpow :
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) ≤
        (2 : ℕ) ^ mixedClassTwoFixedSquareLowThresholdExponent n d := by
    calc
      _ ≤ (2 : ℕ) ^ (2 * d) * (4 * 2 ^ (n / 32 + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) :=
        Nat.mul_le_mul hrot (by gcongr; exact rank_add_one_le_two_pow hn hrank)
      _ = (2 : ℕ) ^ ((n + d) ^ 2 / 8) * 2 ^ (2 * d) * 2 ^ n * 2 ^ 2 * 2 ^ (n / 32 + 1) := by ring
      _ = _ := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, mixedClassTwoFixedSquareLowThresholdExponent]
  calc
    _ ≤ (2 : ℝ) ^ (mixedClassTwoFixedSquareLowThresholdExponent n d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mixed_class_two_fixed_square_low_threshold_exponent_le hn hrank])

/-- The fixed-square lift weight absorbs the constant in the effective
kernel bound and the external factor `2 ^ n`. -/
theorem mixed_class_two_fixed_square_lift_weight_253_count_le {n d s C K : ℕ}
    (hn : 253 ≤ n) (hrank : 25 * d ≤ 21 * n) (hs : s ≤ d) (hC : C ≤ 2 ^ n)
    (hK : (K : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ))) :
    ((2 ^ n * K *
      (((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - (n : ℝ)) := by
  have hCr : (C : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hC
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ n * (C * (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ))) *
        (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity))
        (mixed_class_two_fixed_square_lift_weight_253_le hn hrank hs)
        (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ))) *
        (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) := by gcongr
    _ = _ := by
      simp only [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      congr 1
      ring

/-- The fixed-square lift bound at the original threshold. -/
theorem mixed_class_two_fixed_square_lift_weight_low_threshold_le {n d s : ℕ} (hn : 257 ≤ n)
    (hrank : 25 * d ≤ 21 * n) (hs : s ≤ d) :
    ((((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) :=
  mixed_class_two_fixed_square_lift_weight_253_le ((by decide : 253 ≤ 257).trans hn) hrank hs

/-- The weighted fixed-square lift bound at the original threshold. -/
theorem mixed_class_two_fixed_square_lift_weight_low_threshold_count_le {n d s C K : ℕ}
    (hn : 257 ≤ n) (hrank : 25 * d ≤ 21 * n) (hs : s ≤ d) (hC : C ≤ 2 ^ n)
    (hK : (K : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ))) :
    ((2 ^ n * K *
      (((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - (n : ℝ)) :=
  mixed_class_two_fixed_square_lift_weight_253_count_le ((by decide : 253 ≤ 257).trans hn)
    hrank hs hC hK

end Erdos1160

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_weight_253_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_weight_253_le

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_weight_253_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_weight_253_count_le

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_weight_low_threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_weight_low_threshold_le

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_weight_low_threshold_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_weight_low_threshold_count_le
