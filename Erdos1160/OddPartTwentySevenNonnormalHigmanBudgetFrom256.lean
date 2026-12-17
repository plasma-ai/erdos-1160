module

public import Erdos1160.NilpotentOddOrderBound
public import Mathlib.Data.Nat.Choose.Cast

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

/-- The extension weights for the nonnormal odd-part-twenty-seven layers
fit the Higman exponent over a large binary core. -/
theorem higmanExponent_odd_part_twenty_seven_nonnormal_high_from_256 {m r s d c b : ℕ}
    (hm : m = r + s) (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r)
    (hs : 8 ≤ s) (hd : d ≤ 3) (hds : d + 6 ≤ s) (hc : c ≤ 21) (hb : b ≤ 2252) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((d * r.choose 2 + c * r + b : ℕ) : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  let D : ℝ := d
  let C : ℝ := c
  let B : ℝ := b
  have hR : 180 ≤ R := by
    have h : 180 ≤ r := by omega
    dsimp only [R]
    exact_mod_cast h
  have hS : 8 ≤ S := by
    dsimp only [S]
    exact_mod_cast hs
  have hD : D ≤ 3 := by
    dsimp only [D]
    exact_mod_cast hd
  have hDS : D + 6 ≤ S := by
    dsimp only [D, S]
    exact_mod_cast hds
  have hC : C ≤ 21 := by
    dsimp only [C]
    exact_mod_cast hc
  have hB : B ≤ 2252 := by
    dsimp only [B]
    exact_mod_cast hb
  have hquadratic : 5 / 18 ≤ 2 / 9 * (S - 1) - D / 2 := by
    linarith only [hD, hDS]
  have hproduct : 7 * 5 ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
      (by linarith only [hS])
  have hlinear : -16 ≤ 2 / 9 * (S - 1) * (S - 3) - C - 2 := by
    linarith only [hproduct, hC]
  have hconstant : -2265 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - B := by
    have hshift : 0 ≤ S - 8 := sub_nonneg.mpr hS
    nlinarith only [hB, hshift, sq_nonneg (S - 8),
      mul_nonneg hshift (sq_nonneg (S - 8))]
  have hR0 : 0 ≤ R := by positivity
  have hmargin : 0 ≤ 5 * R ^ 2 / 18 - 16 * R - 2265 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hR0]
  have hbudget : 0 ≤ (2 / 9 * (S - 1) - D / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - C - 2) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - B) +
      D * R / 2 := by
    have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
    have hl := mul_le_mul_of_nonneg_right hlinear hR0
    have hcross : 0 ≤ D * R / 2 := by positivity
    linarith only [hmargin, hq, hl, hconstant, hcross]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul]
  rw [hmr]
  convert hbudget using 1
  ring

/-- The triangular presentation bound absorbs the extension weights for
the nonnormal odd-part-twenty-seven layers over a small binary core. -/
theorem higmanExponent_odd_part_twenty_seven_nonnormal_low_from_256 {m r d c b : ℕ}
    (hm256 : 256 ≤ m) (hr : 10 * r ≤ 7 * m) (hd : d ≤ 3) (hc : c ≤ 21) (hb : b ≤ 2252) :
    ((r + 1).choose 3 : ℝ) +
      ((d * r.choose 2 + c * r + b : ℕ) : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let T : ℝ := m
  have hR0 : 0 ≤ R := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hT : 256 ≤ T := by
    dsimp only [T]
    exact_mod_cast hm256
  have hRt : R ≤ 7 * T / 10 := by
    have h : 10 * R ≤ 7 * T := by
      dsimp only [R, T]
      exact_mod_cast hr
    linarith only [h]
  have hRT : R ≤ T := by linarith only [hRt, hT0]
  have hR2 := pow_le_pow_left₀ hR0 hRT 2
  have hR3 := pow_le_pow_left₀ hR0 hRt 3
  have hcode : ((r + 1).choose 3 : ℝ) ≤ R ^ 3 / 6 := choose_three_le_cube_div r
  have hD : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  have hC : (c : ℝ) ≤ 21 := by exact_mod_cast hc
  have hB : (b : ℝ) ≤ 2252 := by exact_mod_cast hb
  have hchooseR : (r.choose 2 : ℝ) ≤ R ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change R * (R - 1) / 2 ≤ _
    nlinarith only [hR0]
  have hA : (d : ℝ) * (r.choose 2 : ℝ) ≤ 3 * (R ^ 2 / 2) :=
    mul_le_mul hD hchooseR (by positivity) (by norm_num)
  have hlinear := mul_le_mul_of_nonneg_right hC hR0
  calc
    _ ≤ 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 24 * T + 2252 := by
      simp only [Nat.cast_add, Nat.cast_mul]
      change ((r + 1).choose 3 : ℝ) +
        ((d : ℝ) * (r.choose 2 : ℝ) + c * R + b) + 3 * T ≤ _
      nlinarith only [hcode, hA, hlinear, hB, hR2, hR3, hRT]
    _ ≤ _ := by
      change 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 24 * T + 2252 ≤
        2 / 27 * T ^ 3 - 4 / 9 * T ^ 2 + 2 / 9 * T - 2
      have hshift : 0 ≤ T - 256 := sub_nonneg.mpr hT
      nlinarith only [hshift, sq_nonneg (T - 256),
        mul_nonneg hshift (sq_nonneg (T - 256))]

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_odd_part_twenty_seven_nonnormal_high_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_odd_part_twenty_seven_nonnormal_high_from_256

/-- info: 'Erdos1160.higmanExponent_odd_part_twenty_seven_nonnormal_low_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_odd_part_twenty_seven_nonnormal_low_from_256
