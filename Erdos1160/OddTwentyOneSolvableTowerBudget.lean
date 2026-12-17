module

public import Erdos1160.OddTwentyOneOrder1344RobustBudget

import all Erdos1160.OddTwentyOneOrder1344RobustBudget
import Erdos1160.NilpotentOddOrderBound
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The allowance for solvable odd-part-twenty-one core quotients
-/

@[expose] public section

namespace Erdos1160

/-- The extension weights for the three possible quotient exponents. -/
def oddTwentyOneSolvableTowerWeight (r : ℕ) : ℕ → ℕ
  | 0 => 4 * r + 5
  | 1 => r.choose 2 + 7 * r + 20
  | _ + 2 => 2 * r.choose 2 + 11 * r + 44

private theorem oddTwentyOneSolvableTowerWeight_le {r u : ℕ} (hu : u ≤ 2) :
    oddTwentyOneSolvableTowerWeight r u ≤ u * r.choose 2 + 11 * r + 44 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
    simp [oddTwentyOneSolvableTowerWeight] <;> omega

private theorem higmanExponent_odd_twenty_one_solvable_tower_low_from_256 {m r u : ℕ}
    (hm : 256 ≤ m) (hr : 10 * r ≤ 7 * m) (hu : u ≤ 2) :
    ((r + 1).choose 3 : ℝ) + (oddTwentyOneSolvableTowerWeight r u : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let T : ℝ := m
  have hR0 : 0 ≤ R := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hT : 256 ≤ T := by
    dsimp only [T]
    exact_mod_cast hm
  have hRt : R ≤ 7 * T / 10 := by
    have h : 10 * R ≤ 7 * T := by
      dsimp only [R, T]
      exact_mod_cast hr
    linarith only [h]
  have hRT : R ≤ T := by linarith only [hRt, hT0]
  have hR2 := pow_le_pow_left₀ hR0 hRT 2
  have hR3 := pow_le_pow_left₀ hR0 hRt 3
  have hcode : ((r + 1).choose 3 : ℝ) ≤ R ^ 3 / 6 := choose_three_le_cube_div r
  have hw : (oddTwentyOneSolvableTowerWeight r u : ℝ) ≤
      (u : ℝ) * (r.choose 2 : ℝ) + 11 * R + 44 := by
    dsimp only [R]
    exact_mod_cast (oddTwentyOneSolvableTowerWeight_le (r := r) hu)
  have hchooseR : (r.choose 2 : ℝ) ≤ R ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change R * (R - 1) / 2 ≤ _
    nlinarith only [hR0]
  have hU : (u : ℝ) ≤ 2 := by exact_mod_cast hu
  have hchoose : (u : ℝ) * (r.choose 2 : ℝ) ≤ 2 * (R ^ 2 / 2) :=
    mul_le_mul hU hchooseR (by positivity) (by norm_num)
  calc
    _ ≤ 343 / 6000 * T ^ 3 + T ^ 2 + 14 * T + 44 := by
      change ((r + 1).choose 3 : ℝ) + (oddTwentyOneSolvableTowerWeight r u : ℝ) + 3 * T ≤ _
      nlinarith only [hcode, hw, hchoose, hR2, hR3, hRT]
    _ ≤ _ := by
      change 343 / 6000 * T ^ 3 + T ^ 2 + 14 * T + 44 ≤
        2 / 27 * T ^ 3 - 4 / 9 * T ^ 2 + 2 / 9 * T - 2
      have hshift : 0 ≤ T - 256 := sub_nonneg.mpr hT
      nlinarith only [hshift, sq_nonneg (T - 256),
        mul_nonneg hshift (sq_nonneg (T - 256))]

private theorem higmanExponent_odd_twenty_one_solvable_tower_high_from_256 {m r s u : ℕ}
    (hm : m = r + s) (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r)
    (hu : u ≤ 2) (hs : u + 5 ≤ s) :
    higmanExponent (r + 1) - (r : ℝ) + (oddTwentyOneSolvableTowerWeight r u : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  let U : ℝ := u
  have hR : 180 ≤ R := by
    dsimp only [R]
    exact_mod_cast (show 180 ≤ r by omega)
  have hR0 : 0 ≤ R := by positivity
  have hS : 5 ≤ S := by
    dsimp only [S]
    exact_mod_cast (show 5 ≤ s by omega)
  have hU : U ≤ 2 := by
    dsimp only [U]
    exact_mod_cast hu
  have hUS : U + 5 ≤ S := by
    dsimp only [U, S]
    exact_mod_cast hs
  have hquadratic : 1 / 3 ≤ 2 / 9 * (S - 1) - U / 2 := by
    linarith only [hU, hUS]
  have hproduct : 4 * 2 ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
      (by linarith only [hS])
  have hlinear : -12 ≤ 2 / 9 * (S - 1) * (S - 3) - 13 := by
    linarith only [hproduct]
  have hconstant : -64 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 44 := by
    have hshift : 0 ≤ S - 5 := sub_nonneg.mpr hS
    nlinarith only [sq_nonneg (4 * S - 25), mul_nonneg hshift (sq_nonneg (S - 5))]
  have hmargin : 0 ≤ R ^ 2 / 3 - 12 * R - 64 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hR0]
  have hgap : 0 ≤ (2 / 9 * (S - 1) - U / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - 13) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 44) +
      U * R / 2 := by
    have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
    have hl := mul_le_mul_of_nonneg_right hlinear hR0
    have hcross : 0 ≤ U * R / 2 := by positivity
    linarith only [hmargin, hq, hl, hconstant, hcross]
  have hlim : higmanExponent (r + 1) - (r : ℝ) +
      ((u * r.choose 2 + 11 * r + 44 : ℕ) : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    apply sub_nonneg.mp
    have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
    unfold higmanExponent
    simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hmr]
    convert hgap using 1
    ring
  have hweight : (oddTwentyOneSolvableTowerWeight r u : ℝ) ≤
      ((u * r.choose 2 + 11 * r + 44 : ℕ) : ℝ) := by
    exact_mod_cast (oddTwentyOneSolvableTowerWeight_le (r := r) hu)
  linarith only [hlim, hweight]

/-- Each solvable core quotient tower fits the per-order allowance, with
the quotient exponent between zero and two. -/
theorem mul_odd_twenty_one_solvable_tower_count_le {M C r u m L N : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hu : u ≤ 2) (hn : 2 ^ r * (2 ^ u * 21) < 2 ^ m)
    (hcount : N ≤ g (2 ^ r) * 2 ^ oddTwentyOneSolvableTowerWeight r u) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have hru : r + u + 5 ≤ m := by
    have h : (2 : ℕ) ^ (r + u + 4) < 2 ^ m := by
      calc
        _ = 2 ^ r * (2 ^ u * 2 ^ 4) := by rw [pow_add, pow_add, mul_assoc]
        _ ≤ 2 ^ r * (2 ^ u * 21) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (by decide : (2 : ℕ) ^ 4 ≤ 21))
        _ < _ := hn
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hsum : m = r + (m - r) := (Nat.add_sub_of_le (by omega : r ≤ m)).symm
  apply mul_odd_twenty_one_order1344_count_le_of_arithmetic hpower hm hM hbudget hcount
  · intro hr
    exact higmanExponent_odd_twenty_one_solvable_tower_low_from_256 hm hr hu
  · intro hr
    exact higmanExponent_odd_twenty_one_solvable_tower_high_from_256 hsum hm hr hu (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_solvable_tower_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_solvable_tower_count_le
