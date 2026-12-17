module

public import Erdos1160.Hypotheses
public import Mathlib.Data.Nat.Choose.Cast

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

/-- The mixed prime-square count over a large binary core fits the Higman
exponent with room for the linear costs of pooling the orders and ranks. -/
theorem higmanExponent_prime_square_high_from_256 {m r s u : ℕ} (hm : m = r + s)
    (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r)
    (hu : 0 < u) (hus : u + 5 ≤ s) (hu2 : 2 * u ≤ s + 1) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((min 3 u * r.choose 2 + r * (u + 1).choose 2 + 4 * r + 3 * s + 4 : ℕ) : ℝ) +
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
  have huHalf : U ≤ (S + 1) / 2 := by
    have h : 2 * U ≤ S + 1 := by
      dsimp only [U, S]
      exact_mod_cast hu2
    linarith only [h]
  have huProduct : U * (U + 1) ≤ (S + 1) / 2 * ((S + 3) / 2) :=
    mul_le_mul huHalf (by linarith only [huHalf]) (by positivity) (by linarith only [hS])
  have hquadratic : 1 / 18 ≤ 2 / 9 * (S - 1) - d / 2 := by
    linarith only [hd3, hdU, hUS]
  have hlinear : -11 ≤ 2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 6 := by
    nlinarith only [huProduct, sq_nonneg (7 * S - 50)]
  have hconstant : -50 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 6 * S - 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg (S - 6)),
      sq_nonneg (4 * S - 31)]
  have hr0 : 0 ≤ R := by positivity
  have hbudget : 0 ≤ (2 / 9 * (S - 1) - d / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 6) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 6 * S - 4) +
      d * R / 2 := by
    have hcross : 0 ≤ d * R / 2 := by positivity
    have hRquad := mul_nonneg (sub_nonneg.mpr hR) hr0
    by_cases hs : 9 ≤ s
    · have hS9 : 9 ≤ S := by
        dsimp only [S]
        exact_mod_cast hs
      have hquadratic' : 5 / 18 ≤ 2 / 9 * (S - 1) - d / 2 := by
        linarith only [hS9, hd3]
      have hmargin : 0 ≤ 5 * R ^ 2 / 18 - 11 * R - 50 := by
        nlinarith only [hR, hRquad]
      have hq := mul_le_mul_of_nonneg_right hquadratic' (sq_nonneg R)
      have hl := mul_le_mul_of_nonneg_right hlinear hr0
      linarith only [hmargin, hq, hl, hconstant, hcross]
    · have hu3 : U ≤ 3 := by
        have h : u ≤ 3 := by omega
        dsimp only [U]
        exact_mod_cast h
      have huSmall : U * (U + 1) ≤ 3 * 4 :=
        mul_le_mul hu3 (by linarith only [hu3]) (by positivity) (by norm_num)
      have hsSmall : 5 * 3 ≤ (S - 1) * (S - 3) :=
        mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
          (by linarith only [hS])
      have hlinear' : -9 ≤ 2 / 9 * (S - 1) * (S - 3) - U * (U + 1) / 2 - 6 := by
        linarith only [huSmall, hsSmall]
      have hmargin : 0 ≤ R ^ 2 / 18 - 9 * R - 50 := by
        nlinarith only [hR, hRquad]
      have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
      have hl := mul_le_mul_of_nonneg_right hlinear' hr0
      linarith only [hmargin, hq, hl, hconstant, hcross]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmr]
  convert hbudget using 1
  ring

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_prime_square_high_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_prime_square_high_from_256
