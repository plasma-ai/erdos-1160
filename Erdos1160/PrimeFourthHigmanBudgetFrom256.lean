module

public import Erdos1160.NilpotentOddOrderBound

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

/-- The mixed prime-fourth-power count over a large binary core fits the Higman
exponent with room for the linear costs of pooling the orders and ranks. -/
theorem higmanExponent_prime_fourth_high_from_256 {m r s u : ℕ} (hm : m = r + s)
    (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r)
    (hu : 0 < u) (hus : u + 10 ≤ s) (hu2 : 2 * u ≤ s + 2) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((min 6 u * r.choose 2 + r * (u + 1).choose 2 + 8 * r + 9 * s + 18 : ℕ) : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  let U : ℝ := u
  let d : ℝ := (min 6 u : ℕ)
  have hR : 180 ≤ R := by
    have h : 180 ≤ r := by omega
    dsimp only [R]
    exact_mod_cast h
  have hS : 11 ≤ S := by
    have h : 11 ≤ s := by omega
    dsimp only [S]
    exact_mod_cast h
  have hd6 : d ≤ 6 := by
    dsimp only [d]
    exact_mod_cast (min_le_left (6 : ℕ) u)
  have hdU : d ≤ U := by
    dsimp only [d, U]
    exact_mod_cast (min_le_right (6 : ℕ) u)
  have hUS : U + 10 ≤ S := by
    dsimp only [U, S]
    exact_mod_cast hus
  have huHalf : U ≤ (S + 2) / 2 := by
    have h : 2 * U ≤ S + 2 := by
      dsimp only [U, S]
      exact_mod_cast hu2
    linarith only [h]
  have huProduct : U * (U + 1) ≤ (S + 2) / 2 * ((S + 4) / 2) :=
    mul_le_mul huHalf (by linarith only [huHalf]) (by positivity) (by linarith only [hS])
  have hquadratic : 1 / 3 ≤ 2 / 9 * (S - 1) - d / 2 := by
    linarith only [hd6, hdU, hUS]
  have hlinear : -18 ≤ 2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 10 := by
    nlinarith only [huProduct, sq_nonneg (14 * S - 118)]
  have hconstant : -105 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 12 * S - 18 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg (S - 11)),
      sq_nonneg (S - 11), hS]
  have hr0 : 0 ≤ R := by positivity
  have hmargin : 0 ≤ R ^ 2 / 3 - 18 * R - 105 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hr0]
  have hbudget : 0 ≤ (2 / 9 * (S - 1) - d / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 10) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 12 * S - 18) +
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

/-- The triangular presentation count supplies the binary kernel bound
when its exponent is at most seven tenths of the full cutoff. -/
theorem higmanExponent_prime_fourth_low_from_256 {m r s u : ℕ} (hm : m = r + s)
    (hm256 : 256 ≤ m) (hr : 10 * r ≤ 7 * m) (hu2 : 2 * u ≤ s + 2) :
    ((r + 1).choose 3 : ℝ) +
      (↑(min 6 u * r.choose 2 + r * (u + 1).choose 2 + 8 * r + 9 * s + 18) : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let x : ℝ := r
  let y : ℝ := s
  let z : ℝ := u
  let t : ℝ := m
  let v := 7 * t / 10
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht256 : 256 ≤ t := by dsimp [t]; exact_mod_cast hm256
  have hsum : t = x + y := by dsimp [t, x, y]; exact_mod_cast hm
  have hxv : x ≤ v := by
    have h := (show 10 * x ≤ 7 * t by dsimp [x, t]; exact_mod_cast hr)
    dsimp [v]
    linarith only [h]
  have hzv : z ≤ (y + 2) / 2 := by
    have h := (show 2 * z ≤ y + 2 by dsimp [z, y]; exact_mod_cast hu2)
    linarith only [h]
  have hpoly : 0 ≤ 7 * (v ^ 2 + v * x + x ^ 2) - 6 * t * (v + x) + 3 * t ^ 2 := by
    rw [show 7 * (v ^ 2 + v * x + x ^ 2) - 6 * t * (v + x) + 3 * t ^ 2 =
      21 / 4 * (v + x - 4 * t / 7) ^ 2 + 7 / 4 * (v - x) ^ 2 + 9 / 7 * t ^ 2 by ring]
    positivity
  have hdiff := mul_nonneg (sub_nonneg.mpr hxv) hpoly
  have hcubic : x ^ 3 / 6 + x * y ^ 2 / 8 ≤ 131 / 2000 * t ^ 3 := by
    rw [show y = t - x by linarith only [hsum]]
    dsimp only [v] at hdiff
    nlinarith only [hdiff, pow_nonneg ht 3]
  have hx2 : x ^ 2 ≤ (7 * t / 10) ^ 2 := pow_le_pow_left₀ hx hxv 2
  have hxy : x * y ≤ t ^ 2 / 4 := by
    rw [hsum]
    nlinarith only [sq_nonneg (x - y)]
  have hcode : ((r + 1).choose 3 : ℝ) ≤ x ^ 3 / 6 := choose_three_le_cube_div r
  have hd : (min 6 u : ℝ) ≤ 6 := by exact_mod_cast (min_le_left (6 : ℕ) u)
  have hr2 : (r.choose 2 : ℝ) ≤ x ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change (x * (x - 1) / 2) ≤ _
    nlinarith only [hx]
  have hA : (min 6 u : ℝ) * (r.choose 2 : ℝ) ≤ 6 * (x ^ 2 / 2) :=
    mul_le_mul hd hr2 (by positivity) (by norm_num)
  have hz2 : z ^ 2 ≤ ((y + 2) / 2) ^ 2 := pow_le_pow_left₀ hz hzv 2
  have hB : x * ((u + 1).choose 2 : ℝ) ≤
      x * (y ^ 2 / 8 + 3 * y / 4 + 1) := by
    apply mul_le_mul_of_nonneg_left _ hx
    rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    change (z + 1) * (z + 1 - 1) / 2 ≤ _
    nlinarith only [hz2, hzv]
  calc
    _ ≤ 131 / 2000 * t ^ 3 + 83 / 50 * t ^ 2 + 13 * t + 18 := by
      push_cast
      change ((r + 1).choose 3 : ℝ) + ((min 6 u : ℝ) * (r.choose 2 : ℝ) +
        x * ((u + 1).choose 2 : ℝ) + 8 * x + 9 * y + 18) + 3 * t ≤ _
      nlinarith only [hcode, hA, hB, hcubic, hx2, hxy, hsum, ht]
    _ ≤ _ := by
      change 131 / 2000 * t ^ 3 + 83 / 50 * t ^ 2 + 13 * t + 18 ≤
        2 / 27 * t ^ 3 - 4 / 9 * t ^ 2 + 2 / 9 * t - 2
      have hshift : 0 ≤ t - 256 := sub_nonneg.mpr ht256
      nlinarith only [hshift, sq_nonneg (t - 256),
        mul_nonneg hshift (sq_nonneg (t - 256))]

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_prime_fourth_high_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_prime_fourth_high_from_256

/-- info: 'Erdos1160.higmanExponent_prime_fourth_low_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_prime_fourth_low_from_256
