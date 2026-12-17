module

public import Erdos1160.OddPartTwentySevenCountBudget

import all Erdos1160.OddPartTwentySevenCountBudget
import all Erdos1160.PrimeSquareCountBudget
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The allowance for the full order-1344 quotient count
-/

@[expose] public section

namespace Erdos1160

/-- The fixed quotient weight fits the Higman exponent over a large binary core. -/
private theorem higmanExponent_odd_twenty_one_order1344_full_high_from_256 {m r s : ℕ}
    (hm : m = r + s) (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r) (hs : 11 ≤ s) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((r * r + r.choose 2 + 132 * r + 267 : ℕ) : ℝ) + 3 * (m : ℝ) ≤
      higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  have hR : 180 ≤ R := by
    dsimp only [R]
    exact_mod_cast (show 180 ≤ r by omega)
  have hS : 11 ≤ S := by
    dsimp only [S]
    exact_mod_cast hs
  have hquadratic : 13 / 18 ≤ 2 / 9 * (S - 1) - 3 / 2 := by
    linarith only [hS]
  have hproduct : 10 * 8 ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
      (by linarith only [hS])
  have hlinear : -116 ≤ 2 / 9 * (S - 1) * (S - 3) - 267 / 2 := by
    linarith only [hproduct]
  have hconstant : -267 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 267 := by
    have hshift : 0 ≤ S - 11 := sub_nonneg.mpr hS
    nlinarith only [hshift, sq_nonneg (S - 11),
      mul_nonneg hshift (sq_nonneg (S - 11))]
  have hR0 : 0 ≤ R := by positivity
  have hmargin : 0 ≤ 13 * R ^ 2 / 18 - 116 * R - 267 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hR0]
  have hgap : 0 ≤ (2 / 9 * (S - 1) - 3 / 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - 267 / 2) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 267) := by
    have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
    have hl := mul_le_mul_of_nonneg_right hlinear hR0
    linarith only [hmargin, hq, hl, hconstant]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmr]
  convert hgap using 1
  ring

/-- The triangular presentation bound absorbs the fixed quotient weight over
a small binary core. -/
private theorem higmanExponent_odd_twenty_one_order1344_full_low_from_256 {m r : ℕ}
    (hm256 : 256 ≤ m) (hr : 10 * r ≤ 7 * m) :
    ((r + 1).choose 3 : ℝ) +
      ((r * r + r.choose 2 + 132 * r + 267 : ℕ) : ℝ) + 3 * (m : ℝ) ≤
      higmanExponent m := by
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
  have hchooseR : (r.choose 2 : ℝ) ≤ R ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change R * (R - 1) / 2 ≤ _
    nlinarith only [hR0]
  calc
    _ ≤ 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 135 * T + 267 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      change ((r + 1).choose 3 : ℝ) + (R * R + (r.choose 2 : ℝ) + 132 * R + 267) +
        3 * T ≤ _
      nlinarith only [hcode, hchooseR, hR2, hR3, hRT]
    _ ≤ _ := by
      change 343 / 6000 * T ^ 3 + 3 / 2 * T ^ 2 + 135 * T + 267 ≤
        2 / 27 * T ^ 3 - 4 / 9 * T ^ 2 + 2 / 9 * T - 2
      have hshift : 0 ≤ T - 256 := sub_nonneg.mpr hT
      nlinarith only [hshift, sq_nonneg (T - 256),
        mul_nonneg hshift (sq_nonneg (T - 256))]

/-- An order-1344 quotient count with the indicated extension weight fits the
per-order allowance. -/
theorem mul_odd_twenty_one_order1344_full_count_le {M C r m L N : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ r * 1344 < 2 ^ m)
    (hcount : N ≤ g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 132 * r + 267)) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  let s := m - r
  let w := r * r + r.choose 2 + 132 * r + 267
  have hrs : r + 11 ≤ m := by
    have h := (Nat.mul_le_mul_left (2 ^ r) (by decide : (2 : ℕ) ^ 10 ≤ 1344)).trans_lt hn
    rw [← pow_add] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hsum : m = r + s := (Nat.add_sub_of_le (by omega : r ≤ m)).symm
  have hs : 11 ≤ s := by omega
  have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hr : 10 * r ≤ 7 * m
    · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r,
        higmanExponent_odd_twenty_one_order1344_full_low_from_256 hm hr⟩
    · exact ⟨higmanExponent (r + 1) - (r : ℝ), hpower r (by omega),
        higmanExponent_odd_twenty_one_order1344_full_high_from_256 hsum hm (by omega) hs⟩
  obtain ⟨e, he, hgap⟩ := hcore
  have hb : L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) ≤ g (2 ^ m) :=
    mul_oddPartTwentySeven_weight_le (r := r) (w := w) hm hbudget he hgap
  calc
    _ ≤ L * 2 ^ m * (g (2 ^ r) * 2 ^ w) := Nat.mul_le_mul_left _ hcount
    _ = L * 2 ^ m * (2 ^ w * g (2 ^ r)) := by rw [Nat.mul_comm (g (2 ^ r))]
    _ ≤ L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m))
    _ ≤ _ := hb

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_order1344_full_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_order1344_full_count_le
