module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponent allowances for a solvable odd Hall subgroup in the binary-core quotient
-/

@[expose] public section

namespace Erdos1160

/-- The relative Sylow count and the solvable odd subgroup count fit the
Higman gap when the binary bound applies at the actual binary exponent. -/
theorem higmanExponent_relative_odd_hall_high (a t : ℕ)
    (ht : 5 ≤ t) (hm : 336 ≤ a + 1 + t) :
    higmanExponent (a + 1) + (a : ℝ) ^ 2 + a + 2 * a * (t + 1) +
      ((t : ℝ) + 1) ^ 3 / 15 + 3 / 2 * (t + 1) + 2 * ((a : ℝ) + 1 + t) ≤
        higmanExponent (a + 1 + t) := by
  let x : ℝ := a
  let y : ℝ := t
  let A := 2 * y / 9 - 1
  let B := 2 * y ^ 2 / 9 - 22 * y / 9 - 5
  let D := y ^ 3 / 135 - 19 * y ^ 2 / 45 - 373 * y / 90 - 107 / 30
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 5 ≤ y := by dsimp [y]; exact_mod_cast ht
  have hy₀ : 0 ≤ y := by linarith
  have hgap : higmanExponent (a + 1 + t) -
      (higmanExponent (a + 1) + x ^ 2 + x + 2 * x * (y + 1) +
        (y + 1) ^ 3 / 15 + 3 / 2 * (y + 1) + 2 * (x + 1 + y)) =
      A * x ^ 2 + B * x + D := by
    dsimp [higmanExponent, x, y, A, B, D]
    push_cast
    ring
  change _ ≤ higmanExponent (a + 1 + t)
  rw [← sub_nonneg, hgap]
  have ha : 1 / 9 ≤ A := by dsimp [A]; linarith only [hy]
  by_cases hlarge : 80 ≤ t
  · have hy80 : 0 ≤ y - 80 := sub_nonneg.mpr (by dsimp [y]; exact_mod_cast hlarge)
    have hB : B = 2 / 9 * (y - 80) ^ 2 + 298 / 9 * (y - 80) + 3665 / 3 := by
      dsimp [B]
      ring
    have hD : D = (y - 80) ^ 3 / 135 + 61 / 45 * (y - 80) ^ 2 +
        6347 / 90 * (y - 80) + 203917 / 270 := by
      dsimp [D]
      ring
    have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1 / 9).trans ha
    rw [hB, hD]
    positivity
  · have hy80 : y ≤ 80 := by dsimp [y]; exact_mod_cast (show t ≤ 80 by omega)
    have hx256 : 256 ≤ x := by dsimp [x]; exact_mod_cast (show 256 ≤ a by omega)
    have hB : -12 ≤ B := by
      dsimp [B]
      nlinarith only [sq_nonneg (y - 11 / 2)]
    have hD : -3041 ≤ D := by
      have hysq : y ^ 2 ≤ 80 ^ 2 := pow_le_pow_left₀ hy₀ hy80 2
      have hycube : 0 ≤ y ^ 3 := by positivity
      dsimp [D]
      linarith only [hy80, hysq, hycube]
    have hlower : x ^ 2 / 9 - 12 * x - 3041 ≤ A * x ^ 2 + B * x + D := by
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x), mul_le_mul_of_nonneg_right hB hx, hD]
    apply le_trans ?_ hlower
    have hxshift := sub_nonneg.mpr hx256
    have heq : x ^ 2 / 9 - 12 * x - 3041 =
        (x - 256) ^ 2 / 9 + 404 / 9 * (x - 256) + 10519 / 9 := by ring
    rw [heq]
    positivity

/-- When the binary exponent is below the cutoff, raising it to the
cutoff still leaves room for the relative Sylow and odd Hall counts. -/
theorem higmanExponent_relative_odd_hall_plateau {a M m : ℕ} {s : ℝ}
    (hm : 336 ≤ m) (hM : 3 * M ≤ m) (ha : a < M)
    (hs₀ : 0 ≤ s) (hs : s ≤ m) :
    higmanExponent M + (a : ℝ) ^ 2 + a + 2 * a * s + s ^ 3 / 15 + 3 / 2 * s + 2 * (m : ℝ) ≤
      higmanExponent m := by
  let x : ℝ := a
  let y : ℝ := m
  let z : ℝ := M
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 336 ≤ y := by dsimp [y]; exact_mod_cast hm
  have hy₀ : 0 ≤ y := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hza : x ≤ z := by dsimp [x, z]; exact_mod_cast ha.le
  have hzy : z ≤ y / 3 := by
    have h : 3 * z ≤ y := by dsimp [z, y]; exact_mod_cast hM
    linarith only [h]
  have hxy : x ≤ y / 3 := hza.trans hzy
  have hJ : higmanExponent M ≤ 2 / 729 * y ^ 3 := by
    have hcube : z ^ 3 ≤ (y / 3) ^ 3 := pow_le_pow_left₀ hz hzy 3
    change 2 / 27 * z ^ 3 - 4 / 9 * z ^ 2 + 2 / 9 * z - 2 ≤ _
    nlinarith only [hcube, sq_nonneg (z - 1 / 4)]
  have hxsq : x ^ 2 ≤ (y / 3) ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hscube : s ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hs₀ hs 3
  have hmix : x * s ≤ (y / 3) * y := mul_le_mul hxy hs hs₀ (by positivity)
  calc
    _ ≤ 2 / 729 * y ^ 3 + y ^ 3 / 15 + 7 / 9 * y ^ 2 + 23 / 6 * y := by
      change higmanExponent M + x ^ 2 + x + 2 * x * s + s ^ 3 / 15 + 3 / 2 * s + 2 * y ≤ _
      nlinarith only [hJ, hxy, hxsq, hscube, hmix, hs]
    _ ≤ _ := by
      have hc : 1 / 3 ≤ 17 / 3645 * y - 11 / 9 := by linarith only [hy]
      have hsq := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
      have hlinear := mul_le_mul_of_nonneg_right hy hy₀
      change _ ≤ 2 / 27 * y ^ 3 - 4 / 9 * y ^ 2 + 2 / 9 * y - 2
      nlinarith only [hsq, hlinear, hy]

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_relative_odd_hall_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_relative_odd_hall_high

/-- info: 'Erdos1160.higmanExponent_relative_odd_hall_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_relative_odd_hall_plateau
