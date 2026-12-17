module

public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Cubic terminal excess on a binary-heavy row
-/

@[expose] public section

namespace Erdos1160

/-- The endpoint inequalities leave a cubic allowance for the terminal census. -/
theorem higmanExponent_binary_heavy_log_budget_with_excess (a t u : ℕ)
    (ht : 165 ≤ t) (htop : 5 * t ≤ 2 * a) (hu : u ≤ 2 * t + 1) :
    (u : ℝ) ^ 3 / 6 + ((a : ℝ) - u) ^ 2 * t / 5 + (t : ℝ) ^ 3 / 15 +
      18 * (t : ℝ) ^ 2 + 5 * (a : ℝ) * t + a + 2 * ((a : ℝ) + t + 1) +
      (t : ℝ) ^ 3 / 3 + (2 * (a : ℝ) - 5 * t) ^ 2 * t / 180 ≤
        higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  let x : ℝ := a
  let y : ℝ := t
  let v : ℝ := u
  let w := 2 * y + 1
  let b := x - 5 * y / 2
  let D := higmanExponent (a + 1 + t) - higmanExponent (a + 1)
  let C (z : ℝ) := z ^ 3 / 6 + (x - z) ^ 2 * y / 5 + y ^ 3 / 15 +
    18 * y ^ 2 + 5 * x * y + x + 2 * (x + y + 1) +
    y ^ 3 / 3 + (2 * x - 5 * y) ^ 2 * y / 180
  have hy : 165 ≤ y := by dsimp [y]; exact_mod_cast ht
  have hy0 : 0 ≤ y := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hx : 5 * y ≤ 2 * x := by dsimp [x, y]; exact_mod_cast htop
  have hv : v ≤ w := by dsimp [v, w, y]; exact_mod_cast hu
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hx]
  have hysq : 165 * y ≤ y ^ 2 := by
    nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy)]
  have htail : 6100 * y + 1200 ≤ 1000 * y ^ 2 := by
    linarith only [hysq, hy]
  have hleft : 0 ≤ D - C 0 := by
    have he : 540 * (D - C 0) =
        b * (180 * y ^ 2 - 2940 * y - 1620) +
          (y ^ 2 * (199 * y - 17190) - 5370 * y - 1080) := by
      dsimp [D, C, b, x, y, higmanExponent]
      push_cast
      ring
    have hlinear : 0 ≤ 180 * y ^ 2 - 2940 * y - 1620 := by
      linarith only [hysq, hy]
    have hcubic : 0 ≤ y ^ 2 * (199 * y - 17190) - 5370 * y - 1080 := by
      have h := mul_le_mul_of_nonneg_left
        (show 1000 ≤ 199 * y - 17190 by linarith only [hy]) (sq_nonneg y)
      nlinarith only [h, htail, hy0]
    apply nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 540)
    rw [he]
    exact add_nonneg (mul_nonneg hb hlinear) hcubic
  have hright : 0 ≤ D - C w := by
    have he : 540 * (D - C w) =
        b * (612 * y ^ 2 - 2724 * y - 1620) +
          (y ^ 2 * (127 * y - 18162) - 6018 * y - 1170) := by
      dsimp [D, C, b, w, x, y, higmanExponent]
      push_cast
      ring
    have hlinear : 0 ≤ 612 * y ^ 2 - 2724 * y - 1620 := by
      linarith only [hysq, hy]
    have hcubic : 0 ≤ y ^ 2 * (127 * y - 18162) - 6018 * y - 1170 := by
      have h := mul_le_mul_of_nonneg_left
        (show 1000 ≤ 127 * y - 18162 by linarith only [hy]) (sq_nonneg y)
      nlinarith only [h, htail, hy0]
    apply nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 540)
    rw [he]
    exact add_nonneg (mul_nonneg hb hlinear) hcubic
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


/-- The floor of the excess in bits, evaluated at the actual dyadic height. -/
def highSocleExcessBits (a m : ℕ) : ℕ :=
  let t := m - (a + 1)
  (60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t) / 180

theorem highSocleExcessBits_le (a t : ℕ) (htop : 5 * t ≤ 2 * a) :
    (highSocleExcessBits a (a + 1 + t) : ℝ) ≤
      (t : ℝ) ^ 3 / 3 + (2 * (a : ℝ) - 5 * t) ^ 2 * t / 180 := by
  let v := 60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t
  have he : highSocleExcessBits a (a + 1 + t) = v / 180 := by simp [highSocleExcessBits, v]
  have hn : v / 180 * 180 ≤ v := Nat.div_mul_le_self v 180
  rw [← he] at hn
  have hr : (highSocleExcessBits a (a + 1 + t) : ℝ) * 180 ≤
      60 * (t : ℝ) ^ 3 + (2 * (a : ℝ) - 5 * t) ^ 2 * t := by
    dsimp [v] at hn
    have hh := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast [Nat.cast_sub htop] at hh
    exact hh
  linarith only [hr]


/-- Every high row has at least twice the square of its total dyadic height in extra bits. -/
theorem two_mul_height_sq_le_highSocleExcessBits (a t : ℕ) (ht : 165 ≤ t) (htop : 5 * t ≤ 2 * a) :
    2 * (a + 1 + t) ^ 2 ≤ highSocleExcessBits a (a + 1 + t) := by
  let z := 2 * a - 5 * t
  have hN : z + 5 * t = 2 * a := Nat.sub_add_cancel htop
  have hR : (z : ℝ) + 5 * (t : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hN
  have hy : (165 : ℝ) ≤ t := by exact_mod_cast ht
  have hz : (z : ℝ) + (7 * (t : ℝ) + 2) = 2 * ((a : ℝ) + 1 + t) := by linarith only [hR]
  have hy2 : 165 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ (t : ℝ)) (sub_nonneg.mpr hy)]
  have hw : 198 * (7 * (t : ℝ) + 2) ^ 2 ≤ 9900 * (t : ℝ) ^ 2 := by nlinarith only [hy2, hy]
  have ht3 : 9900 * (t : ℝ) ^ 2 ≤ 60 * (t : ℝ) ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (t : ℝ))]
  have hsq := mul_le_mul_of_nonneg_right hy (sq_nonneg (z : ℝ))
  have hfull : (2 * ((a : ℝ) + 1 + t) ^ 2) * 180 ≤
      60 * (t : ℝ) ^ 3 + (z : ℝ) ^ 2 * t := by
    calc
      _ = 90 * ((z : ℝ) + (7 * t + 2)) ^ 2 := by rw [hz]; ring
      _ ≤ 165 * (z : ℝ) ^ 2 + 198 * (7 * (t : ℝ) + 2) ^ 2 := by
        nlinarith only [sq_nonneg (5 * (z : ℝ) - 6 * (7 * (t : ℝ) + 2))]
      _ ≤ _ := by nlinarith only [hsq, hw, ht3]
  have he : highSocleExcessBits a (a + 1 + t) = (60 * t ^ 3 + z ^ 2 * t) / 180 := by
    simp [highSocleExcessBits, z]
  rw [he]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 180)).mpr
  exact_mod_cast hfull

end Erdos1160
