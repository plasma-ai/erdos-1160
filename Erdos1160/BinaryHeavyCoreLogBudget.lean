module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Allowance for binary-heavy core quotients
-/

@[expose] public section

namespace Erdos1160

/-- The full interval of quotient exponents fits the Higman increment when
the remaining binary logarithm is at least 165. -/
theorem higmanExponent_core_binary_heavy_log_budget_of_odd_log (a t u : ℕ)
    (ht : 165 ≤ t) (htop : 5 * t ≤ 2 * a) (hu : u ≤ 2 * t + 1) :
    (u : ℝ) ^ 3 / 6 + ((a : ℝ) - u) ^ 2 * t / 5 + (t : ℝ) ^ 3 / 15 +
      18 * (t : ℝ) ^ 2 + 5 * (a : ℝ) * t + a + 2 * ((a : ℝ) + t + 1) ≤
        higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  let x : ℝ := a
  let y : ℝ := t
  let v : ℝ := u
  let w := 2 * y + 1
  let b := x - 5 * y / 2
  let D := higmanExponent (a + 1 + t) - higmanExponent (a + 1)
  let C (z : ℝ) := z ^ 3 / 6 + (x - z) ^ 2 * y / 5 + y ^ 3 / 15 +
    18 * y ^ 2 + 5 * x * y + x + 2 * (x + y + 1)
  have hy : 165 ≤ y := by dsimp [y]; exact_mod_cast ht
  have hy0 : 0 ≤ y := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hx : 5 * y ≤ 2 * x := by dsimp [x, y]; exact_mod_cast htop
  have hv : v ≤ w := by dsimp [v, w, y]; exact_mod_cast hu
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hx]
  have hysq : 165 * y ≤ y ^ 2 := by
    nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy)]
  have htail : 6100 * y + 1200 ≤ 10000 * y ^ 2 := by
    linarith only [hysq, hy]
  have hleft : 0 ≤ D - C 0 := by
    have he : 540 * (D - C 0) =
        12 * b ^ 2 * y + b * (180 * y ^ 2 - 2940 * y - 1620) +
          (y ^ 2 * (379 * y - 17190) - 5370 * y - 1080) := by
      dsimp [D, C, b, x, y, higmanExponent]
      push_cast
      ring
    have hlinear : 0 ≤ 180 * y ^ 2 - 2940 * y - 1620 := by
      linarith only [hysq, hy]
    have hcubic : 0 ≤ y ^ 2 * (379 * y - 17190) - 5370 * y - 1080 := by
      have h := mul_le_mul_of_nonneg_left
        (show 10000 ≤ 379 * y - 17190 by linarith only [hy]) (sq_nonneg y)
      nlinarith only [h, htail, hy0]
    apply nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 540)
    rw [he]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg hb hlinear)) hcubic
  have hright : 0 ≤ D - C w := by
    have he : 540 * (D - C w) =
        12 * b ^ 2 * y + b * (612 * y ^ 2 - 2724 * y - 1620) +
          (y ^ 2 * (307 * y - 18162) - 6018 * y - 1170) := by
      dsimp [D, C, b, w, x, y, higmanExponent]
      push_cast
      ring
    have hlinear : 0 ≤ 612 * y ^ 2 - 2724 * y - 1620 := by
      linarith only [hysq, hy]
    have hcubic : 0 ≤ y ^ 2 * (307 * y - 18162) - 6018 * y - 1170 := by
      have h := mul_le_mul_of_nonneg_left
        (show 10000 ≤ 307 * y - 18162 by linarith only [hy]) (sq_nonneg y)
      nlinarith only [h, htail, hy0]
    apply nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 540)
    rw [he]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg hb hlinear)) hcubic
  have hchord : w * (D - C v) = (w - v) * (D - C 0) + v * (D - C w) +
      w * v * (w - v) * ((w + v) / 6 + y / 5) := by
    dsimp [C]
    ring
  change C v ≤ D
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right ?_ hw
  rw [hchord]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) hleft) (mul_nonneg hv0 hright))
    (by positivity [sub_nonneg.mpr hv])

/-- The binary-heavy logarithmic costs fit the Higman increment. -/
theorem higmanExponent_core_binary_heavy_log_budget (a t u : ℕ)
    (_ha : 1000 ≤ a) (ht : 165 ≤ t) (htop : 5 * t ≤ 2 * a) (hu : u ≤ 2 * t) :
    (u : ℝ) ^ 3 / 6 + ((a : ℝ) - u) ^ 2 * t / 5 + (t : ℝ) ^ 3 / 15 +
      18 * (t : ℝ) ^ 2 + 5 * (a : ℝ) * t + a + 2 * ((a : ℝ) + t + 1) ≤
        higmanExponent (a + 1 + t) - higmanExponent (a + 1) :=
  higmanExponent_core_binary_heavy_log_budget_of_odd_log a t u ht htop (hu.trans (by omega))

/-- The same costs fit when the quotient exponent reaches the extra integer
allowed by the square of the odd part. -/
theorem higmanExponent_core_binary_heavy_log_budget_of_extra_one (a t u : ℕ)
    (_ha : 1000 ≤ a) (ht : 165 ≤ t) (htop : 5 * t ≤ 2 * a)
    (hu : u ≤ 2 * t + 1) (_hua : u ≤ a) :
    (u : ℝ) ^ 3 / 6 + ((a : ℝ) - u) ^ 2 * t / 5 + (t : ℝ) ^ 3 / 15 +
      18 * (t : ℝ) ^ 2 + 5 * (a : ℝ) * t + a + 2 * ((a : ℝ) + t + 1) ≤
        higmanExponent (a + 1 + t) - higmanExponent (a + 1) :=
  higmanExponent_core_binary_heavy_log_budget_of_odd_log a t u ht htop hu

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_core_binary_heavy_log_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_core_binary_heavy_log_budget

/-- info: 'Erdos1160.higmanExponent_core_binary_heavy_log_budget_of_extra_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_core_binary_heavy_log_budget_of_extra_one
