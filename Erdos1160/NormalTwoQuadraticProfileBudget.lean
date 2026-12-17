module

public import Erdos1160.HigmanBound

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic for order-three actions on binary quadratic charts
-/

@[expose] public section

namespace Erdos1160

/-- The common eigenspace cap leaves a quadratic saving in every realized
rank profile. -/
theorem ternary_quadratic_profile_exponent_le {d z : ℕ} (hd : 7 ≤ d) (ha : 9 ≤ d + z) :
    ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) ≤
      (2 / 27 : ℝ) * ((d : ℝ) + z) ^ 3 - ((d : ℝ) + z) ^ 2 / 3 +
        11 * ((d : ℝ) + z) / 12 := by
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hcap : 2 * d - 2 ≤ (d + 1).choose 2 := by
    apply Nat.cast_le (α := ℝ).mp
    rw [Nat.cast_sub (by omega), Nat.cast_choose_two]
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (by linarith : 0 ≤ (d : ℝ) - 3)]
  rw [Nat.cast_mul, Nat.cast_sub hcap, Nat.cast_sub (by omega), Nat.cast_choose_two]
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  let a : ℝ := (d : ℝ) + z
  let e : ℝ := (d : ℝ) - 2 * z
  have haR : (9 : ℝ) ≤ a := by
    dsimp only [a]
    exact_mod_cast ha
  have heR : -2 * a ≤ e := by
    dsimp only [a, e]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  change (z : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) + 1 - 1) / 2 - (2 * (d : ℝ) - 2)) ≤
    (2 / 27 : ℝ) * a ^ 3 - a ^ 2 / 3 + 11 * a / 12
  have heq : (z : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) + 1 - 1) / 2 - (2 * (d : ℝ) - 2)) =
      (2 / 27 : ℝ) * a ^ 3 - a ^ 2 / 3 + 2 * a / 3 +
        ((a / 6 - 2 / 3) * e + e ^ 2 / 6 - (3 * a + e) * e ^ 2 / 54) := by
    dsimp only [a, e]
    ring
  rw [heq]
  by_cases he : 0 ≤ e
  · have hprice : (a / 6 - 2 / 3) * e + e ^ 2 / 6 - (3 * a + e) * e ^ 2 / 54 ≤
        a * e / 6 - a * e ^ 2 / 36 := by
      nlinarith only [mul_nonneg he (sq_nonneg e), mul_nonneg (sq_nonneg e)
        (show 0 ≤ a - 6 by linarith), he]
    have hpay := mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (e - 3))
    nlinarith only [hprice, hpay]
  · have hprice := mul_nonneg (sq_nonneg e) (show 0 ≤ 3 * a + e - 9 by linarith)
    have hlinear := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a / 6 - 2 / 3 by linarith)
      (le_of_not_ge he)
    nlinarith only [hprice, hlinear, haR]

/-- The order-three invariant-kernel budget with two rank choices uses
at most one part in 256 of the Higman endpoint. -/
theorem ternary_quadratic_profile_budget_256 {a d z : ℕ} (ha : 14 ≤ a) (hd : 7 ≤ d)
    (hdz : d + z = a) :
    (256 * ((a : ℝ) + 1) ^ 2) * (2 : ℝ) ^
      ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ higmanExponent (a + 2) := by
  have hcount : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a))
  have hunit : (256 * ((a : ℝ) + 1) ^ 2) ≤ (2 : ℝ) ^ (8 + 2 * (a : ℝ)) := by
    have hp : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_add hp, mul_comm 2 (a : ℝ), Real.rpow_mul hp.le]
    norm_num [Real.rpow_natCast]
    gcongr
  have h := ternary_quadratic_profile_exponent_le (d := d) (z := z) hd (by omega)
  have hdzR : (d : ℝ) + z = a := by exact_mod_cast hdz
  rw [hdzR] at h
  have haR : (14 : ℝ) ≤ a := by exact_mod_cast ha
  have hcomp : 8 + 2 * (a : ℝ) + ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) ≤
      higmanExponent (a + 2) := by
    unfold higmanExponent
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [h, haR, mul_nonneg (show 0 ≤ (a : ℝ) by positivity)
      (sub_nonneg.mpr haR)]
  calc
    _ ≤ (2 : ℝ) ^ (8 + 2 * (a : ℝ)) *
        (2 : ℝ) ^ ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hunit (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcomp

/-- A quarter of the Higman endpoint pays the order-three invariant-kernel
budget with up to two rank choices. -/
theorem ternary_quadratic_profile_budget {a d z : ℕ} (ha : 14 ≤ a) (hd : 7 ≤ d)
    (hdz : d + z = a) :
    (4 * ((a : ℝ) + 1) ^ 2) * (2 : ℝ) ^
      ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ higmanExponent (a + 2) :=
  (by gcongr; norm_num : 4 * ((a : ℝ) + 1) ^ 2 * (2 : ℝ) ^
    ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ) ≤
      256 * ((a : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((z * ((d + 1).choose 2 - (2 * d - 2)) : ℕ) : ℝ)).trans
    (ternary_quadratic_profile_budget_256 ha hd hdz)

end Erdos1160

/-- info: 'Erdos1160.ternary_quadratic_profile_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_quadratic_profile_budget
