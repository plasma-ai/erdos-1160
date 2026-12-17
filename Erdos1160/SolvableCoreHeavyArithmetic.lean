module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allowance for solvable binary-core quotients when the binary part is large
-/

@[expose] public section

namespace Erdos1160

/-- The cubic chief-factor charge for a solvable quotient with binary
exponent at most twice its logarithmic odd part fits the Higman gap when
the binary exponent of the full order exceeds twice the remaining room. -/
theorem higmanExponent_solvable_core_binary_heavy (a t : ℕ)
    (ha : 65536 ≤ a) (ht : 6 ≤ t) (htop : 2 * t ≤ a) :
    higmanExponent (a + 1) + (a : ℝ) ^ 2 + a + 2 * a * t + 7 / 5 * (t : ℝ) ^ 3 +
      18 * (t : ℝ) ^ 2 + 2 * ((a : ℝ) + t) ≤ higmanExponent (a + t) := by
  let x : ℝ := a
  let y : ℝ := t
  let C := 2 / 9 * x ^ 2 * y + 2 / 9 * x * y ^ 2 - 179 / 135 * y ^ 3
  have hx : 65536 ≤ x := by dsimp [x]; exact_mod_cast ha
  have hy : 6 ≤ y := by dsimp [y]; exact_mod_cast ht
  have hxy : 2 * y ≤ x := by dsimp [x, y]; exact_mod_cast htop
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hgap :
      higmanExponent (a + t) -
        (higmanExponent (a + 1) + x ^ 2 + x + 2 * x * y + 7 / 5 * y ^ 3 +
          18 * y ^ 2 + 2 * (x + y)) =
        C - (11 / 9 * x ^ 2 + 26 / 9 * x * y + 166 / 9 * y ^ 2 +
          7 / 3 * x + 16 / 9 * y - 4 / 27) := by
    dsimp [higmanExponent, C, x, y]
    push_cast
    ring
  change _ ≤ higmanExponent (a + t)
  rw [← sub_nonneg, hgap, sub_nonneg]
  by_cases hlarge : 4320 ≤ t
  · have hylarge : 4320 ≤ y := by dsimp [y]; exact_mod_cast hlarge
    have hhalf : y ≤ x / 2 := by linarith only [hxy]
    have hquad := pow_le_pow_left₀ hy0 hhalf 2
    have hmix := mul_le_mul_of_nonneg_left hhalf hx0
    have hlower : 8 * x ^ 2 ≤ C := by
      have hEq : C = x ^ 2 * y / 540 +
          y * (x / 2 - y) * (179 / 135 * y + 119 / 270 * x) := by
        dsimp [C]
        ring
      have hrem : 0 ≤ y * (x / 2 - y) * (179 / 135 * y + 119 / 270 * x) :=
        mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hhalf)) (by positivity)
      have hexp := mul_le_mul_of_nonneg_left hylarge (sq_nonneg x)
      rw [hEq]
      nlinarith only [hrem, hexp]
    have hlin := mul_le_mul_of_nonneg_right hx hx0
    exact le_trans (by nlinarith only [hquad, hmix, hhalf, hlin, sq_nonneg x]) hlower
  · have hsmall : y ≤ 4320 := by dsimp [y]; exact_mod_cast (show t ≤ 4320 by omega)
    have height : y ≤ x / 8 := by linarith only [hx, hsmall]
    have hcoeff : 0 ≤ 2 / 9 * x - 179 / 135 * y := by
      linarith only [height, hx0]
    have hlower : 2 / 9 * x ^ 2 * y ≤ C := by
      have hrem := mul_nonneg (sq_nonneg y) hcoeff
      dsimp [C]
      nlinarith only [hrem]
    have hdy : (1 / 54 : ℝ) * y ≤ 2 / 9 * y - 11 / 9 := by linarith only [hy]
    have hquad := mul_le_mul_of_nonneg_right height hy0
    have hx432 : 432 ≤ x := by linarith only [hx]
    have hax : 8 * (x * y) ≤ x ^ 2 * y / 54 := by
      have hmul := mul_le_mul_of_nonneg_right hx432 (mul_nonneg hx0 hy0)
      nlinarith only [hmul]
    have hlinx := mul_le_mul_of_nonneg_left hy hx0
    have hliny := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ x by linarith only [hx]) hy0
    refine le_trans ?_ hlower
    nlinarith only [hquad, hax, hlinx, hliny,
      mul_le_mul_of_nonneg_left hdy (sq_nonneg x)]


/-- The narrower range of remaining dyadic exponents gives the same
Higman allowance down to the strict finite-to-tail join. -/
theorem higmanExponent_solvable_core_binary_heavy_of_five_mul_le (a t : ℕ)
    (ha : 183 ≤ a) (ht : 6 ≤ t) (htop : 5 * t ≤ 2 * a) :
    higmanExponent (a + 1) + (a : ℝ) ^ 2 + a + 2 * a * t + 7 / 5 * (t : ℝ) ^ 3 +
      18 * (t : ℝ) ^ 2 + 2 * ((a : ℝ) + t) ≤ higmanExponent (a + t) := by
  let x : ℝ := a
  let y : ℝ := t
  let b := 2 * x / 5
  let D (z : ℝ) := 2 / 9 * x ^ 2 * z + 2 / 9 * x * z ^ 2 - 179 / 135 * z ^ 3 -
    (11 / 9 * x ^ 2 + 26 / 9 * x * z + 166 / 9 * z ^ 2 + 7 / 3 * x + 16 / 9 * z - 4 / 27)
  have hx : 183 ≤ x := by dsimp [x]; exact_mod_cast ha
  have hy : 6 ≤ y := by dsimp [y]; exact_mod_cast ht
  have hxy : 5 * y ≤ 2 * x := by dsimp [x, y]; exact_mod_cast htop
  have hyb : y ≤ b := by dsimp [b]; linarith only [hxy]
  have hb6 : 0 < b - 6 := by dsimp [b]; linarith only [hx]
  have hxshift : 0 ≤ x - 183 := sub_nonneg.mpr hx
  have hD6 : 0 ≤ D 6 := by
    have hshift : D 6 = (x - 183) ^ 2 / 9 + 29 * (x - 183) + 84386 / 135 := by
      dsimp [D]
      ring
    rw [hshift]
    positivity
  have hDb : 0 ≤ D b := by
    have hshift : D b = 668 / 16875 * (x - 183) ^ 3 + 92269 / 5625 * (x - 183) ^ 2 +
        11382677 / 5625 * (x - 183) + 1072931866 / 16875 := by
      dsimp [D, b]
      ring
    rw [hshift]
    positivity
  have hcoeff : 0 ≤ 179 / 135 * (y + 6 + b) + (166 / 9 - 2 * x / 9) := by
    dsimp [b]
    linarith only [hx, hy]
  have hchord : (b - 6) * D y = (b - y) * D 6 + (y - 6) * D b +
      (b - 6) * (y - 6) * (b - y) * (179 / 135 * (y + 6 + b) + (166 / 9 - 2 * x / 9)) := by
    dsimp [D]
    ring
  have hDy : 0 ≤ D y := by
    apply nonneg_of_mul_nonneg_left ?_ hb6
    rw [mul_comm (D y), hchord]
    have h1 := sub_nonneg.mpr hy
    have h2 := sub_nonneg.mpr hyb
    positivity
  have hgap : higmanExponent (a + t) -
      (higmanExponent (a + 1) + x ^ 2 + x + 2 * x * y + 7 / 5 * y ^ 3 +
        18 * y ^ 2 + 2 * (x + y)) = D y := by
    dsimp [higmanExponent, D, x, y]
    push_cast
    ring
  change _ ≤ higmanExponent (a + t)
  rw [← sub_nonneg, hgap]
  exact hDy

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_solvable_core_binary_heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_solvable_core_binary_heavy

/-- info: 'Erdos1160.higmanExponent_solvable_core_binary_heavy_of_five_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_solvable_core_binary_heavy_of_five_mul_le
