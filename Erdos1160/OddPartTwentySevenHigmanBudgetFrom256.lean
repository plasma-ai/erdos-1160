module

public import Erdos1160.NilpotentOddOrderBound
public import Mathlib.Data.Nat.Choose.Cast

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

/-- The mixed count for odd part twenty-seven over a large binary core fits the Higman
exponent with room for the linear costs of pooling the orders and ranks. -/
theorem higmanExponent_odd_part_twenty_seven_high_from_256 {m r s u : ℕ} (hm : m = r + s)
    (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r)
    (hu : 0 < u) (hu5 : u ≤ 5) (hus : u + 5 ≤ s) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((min 3 u * r.choose 2 + r * (u + 1).choose 2 + 6 * r + 24 : ℕ) : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  let U : ℝ := u
  let d : ℝ := (min 3 u : ℕ)
  have hR : 180 ≤ R := by
    have h : 180 ≤ r := by omega
    dsimp only [R]
    exact_mod_cast h
  have hS : 6 ≤ S := by
    have h : 6 ≤ s := by omega
    dsimp only [S]
    exact_mod_cast h
  have hd3 : d ≤ 3 := by
    dsimp only [d]
    exact_mod_cast (min_le_left (3 : ℕ) u)
  have hdU : d ≤ U := by
    dsimp only [d, U]
    exact_mod_cast (min_le_right (3 : ℕ) u)
  have hUS : U + 5 ≤ S := by
    dsimp only [U, S]
    exact_mod_cast hus
  have hU5 : U ≤ 5 := by
    dsimp only [U]
    exact_mod_cast hu5
  have hU0 : 0 ≤ U := by positivity
  have hprod : (U + 4) * (U + 2) ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hUS]) (by linarith only [hUS])
      (by linarith only [hU0]) (by linarith only [hS])
  have hquadratic : 1 / 18 ≤ 2 / 9 * (S - 1) - d / 2 := by
    linarith only [hd3, hdU, hUS]
  have hlinear : -9 ≤ 2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 8 := by
    nlinarith only [hprod, hU5, mul_nonneg hU0 (sub_nonneg.mpr hU5)]
  have hconstant : -50 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 24 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg (S - 6)),
      sq_nonneg (16 * S - 97)]
  have hr0 : 0 ≤ R := by positivity
  have hmargin : 0 ≤ R ^ 2 / 18 - 9 * R - 50 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hr0]
  have hbudget : 0 ≤ (2 / 9 * (S - 1) - d / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 8) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 24) +
      d * R / 2 := by
    have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
    have hl := mul_le_mul_of_nonneg_right hlinear hr0
    have hcross : 0 ≤ d * R / 2 := by positivity
    linarith only [hmargin, hq, hl, hconstant, hcross]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmr]
  convert hbudget using 1
  ring

/-- The triangular presentation count fits the odd part twenty-seven budget
when the binary core exponent is at most seven tenths of the cutoff. -/
theorem higmanExponent_odd_part_twenty_seven_low_from_256 {m r u : ℕ}
    (hm256 : 256 ≤ m) (hr : 10 * r ≤ 7 * m) (hu5 : u ≤ 5) :
    ((r + 1).choose 3 : ℝ) +
      ((min 3 u * r.choose 2 + r * (u + 1).choose 2 + 6 * r + 24 : ℕ) : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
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
  have hmin : ((min 3 u : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast (min_le_left (3 : ℕ) u)
  have hchooseR : (r.choose 2 : ℝ) ≤ R ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change R * (R - 1) / 2 ≤ _
    nlinarith only [hR0]
  have hchooseU : ((u + 1).choose 2 : ℝ) ≤ 15 := by
    have h : (u + 1).choose 2 ≤ 15 :=
      (Nat.choose_le_choose 2 (Nat.succ_le_succ hu5)).trans (by decide)
    exact_mod_cast h
  have hA : ((min 3 u : ℕ) : ℝ) * (r.choose 2 : ℝ) ≤ 3 * (R ^ 2 / 2) :=
    mul_le_mul hmin hchooseR (by positivity) (by norm_num)
  have hB := mul_le_mul_of_nonneg_left hchooseU hR0
  calc
    _ ≤ 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 24 * T + 24 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      change ((r + 1).choose 3 : ℝ) +
        (((min 3 u : ℕ) : ℝ) * (r.choose 2 : ℝ) + R * ((u + 1).choose 2 : ℝ) + 6 * R + 24) +
        3 * T ≤ _
      nlinarith only [hcode, hA, hB, hR2, hR3, hRT]
    _ ≤ _ := by
      change 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 24 * T + 24 ≤
        2 / 27 * T ^ 3 - 4 / 9 * T ^ 2 + 2 / 9 * T - 2
      have hshift : 0 ≤ T - 256 := sub_nonneg.mpr hT
      nlinarith only [hshift, sq_nonneg (T - 256),
        mul_nonneg hshift (sq_nonneg (T - 256))]

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_odd_part_twenty_seven_high_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_odd_part_twenty_seven_high_from_256

/-- info: 'Erdos1160.higmanExponent_odd_part_twenty_seven_low_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_odd_part_twenty_seven_low_from_256
