module

public import Erdos1160.OddPartTwentySevenCountBudget

import all Erdos1160.OddPartTwentySevenCountBudget
import all Erdos1160.PrimeSquareCountBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The allowance for the order-1344 relative Hall counts
-/

@[expose] public section

namespace Erdos1160

private theorem higmanExponent_odd_twenty_one_order1344_robust_low_from_256 {m r w : ℕ}
    (hm : 256 ≤ m) (hr : 10 * r ≤ 7 * m) (hw : w ≤ 2 * r * r + 260 * r + 267) :
    ((r + 1).choose 3 : ℝ) + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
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
  have hweight : (w : ℝ) ≤ 2 * R * R + 260 * R + 267 := by
    dsimp only [R]
    exact_mod_cast hw
  calc
    _ ≤ 343 / 6000 * T ^ 3 + 2 * T ^ 2 + 263 * T + 267 := by
      change ((r + 1).choose 3 : ℝ) + (w : ℝ) + 3 * T ≤ _
      nlinarith only [hcode, hweight, hR2, hR3, hRT]
    _ ≤ _ := by
      change 343 / 6000 * T ^ 3 + 2 * T ^ 2 + 263 * T + 267 ≤
        2 / 27 * T ^ 3 - 4 / 9 * T ^ 2 + 2 / 9 * T - 2
      have hshift : 0 ≤ T - 256 := sub_nonneg.mpr hT
      nlinarith only [hshift, sq_nonneg (T - 256),
        mul_nonneg hshift (sq_nonneg (T - 256))]

private theorem higmanExponent_odd_twenty_one_order1344_two_generator_high_from_256 {m r s : ℕ}
    (hm : m = r + s) (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r) (hs : 15 ≤ s) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((2 * r * r + 260 * r + 267 : ℕ) : ℝ) + 3 * (m : ℝ) ≤
      higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  have hR : 180 ≤ R := by
    dsimp only [R]
    exact_mod_cast (show 180 ≤ r by omega)
  have hR0 : 0 ≤ R := by positivity
  have hS : 15 ≤ S := by
    dsimp only [S]
    exact_mod_cast hs
  have hproduct : 14 * 12 ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
      (by linarith only [hS])
  have hlinear : -225 ≤ 2 / 9 * (S - 1) * (S - 3) - 262 := by
    linarith only [hproduct]
  have hconstant : -300 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 267 := by
    have hshift : 0 ≤ S - 15 := sub_nonneg.mpr hS
    nlinarith only [hshift, sq_nonneg (S - 15),
      mul_nonneg hshift (sq_nonneg (S - 15))]
  have hquadratic : 0 ≤ (2 / 9 * (S - 1) - 2) * R ^ 2 - 225 * R - 300 := by
    by_cases hs31 : s ≤ 31
    · have hR225 : 225 ≤ R := by
        dsimp only [R]
        exact_mod_cast (show 225 ≤ r by omega)
      have hq : 10 / 9 ≤ 2 / 9 * (S - 1) - 2 := by linarith only [hS]
      have hq' := mul_le_mul_of_nonneg_right hq (sq_nonneg R)
      nlinarith only [hq', hR225, mul_nonneg (sub_nonneg.mpr hR225) hR0]
    · have hS32 : 32 ≤ S := by
        dsimp only [S]
        exact_mod_cast (show 32 ≤ s by omega)
      have hq : 44 / 9 ≤ 2 / 9 * (S - 1) - 2 := by linarith only [hS32]
      have hq' := mul_le_mul_of_nonneg_right hq (sq_nonneg R)
      nlinarith only [hq', hR, mul_nonneg (sub_nonneg.mpr hR) hR0]
  have hgap : 0 ≤ (2 / 9 * (S - 1) - 2) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - 262) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 267) := by
    have hl := mul_le_mul_of_nonneg_right hlinear hR0
    linarith only [hquadratic, hl, hconstant]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmr]
  convert hgap using 1
  ring

private theorem higmanExponent_odd_twenty_one_order1344_one_generator_high_from_256 {m r s : ℕ}
    (hm : m = r + s) (hm256 : 256 ≤ m) (hr : 7 * m ≤ 10 * r) (hs : 11 ≤ s) :
    higmanExponent (r + 1) - (r : ℝ) +
      ((r * r + 196 * r + 201 : ℕ) : ℝ) + 3 * (m : ℝ) ≤
      higmanExponent m := by
  let R : ℝ := r
  let S : ℝ := s
  have hR : 180 ≤ R := by
    dsimp only [R]
    exact_mod_cast (show 180 ≤ r by omega)
  have hS : 11 ≤ S := by
    dsimp only [S]
    exact_mod_cast hs
  have hquadratic : 11 / 9 ≤ 2 / 9 * (S - 1) - 1 := by
    linarith only [hS]
  have hproduct : 10 * 8 ≤ (S - 1) * (S - 3) :=
    mul_le_mul (by linarith only [hS]) (by linarith only [hS]) (by norm_num)
      (by linarith only [hS])
  have hlinear : -181 ≤ 2 / 9 * (S - 1) * (S - 3) - 198 := by
    linarith only [hproduct]
  have hconstant : -201 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 201 := by
    have hshift : 0 ≤ S - 11 := sub_nonneg.mpr hS
    nlinarith only [hshift, sq_nonneg (S - 11),
      mul_nonneg hshift (sq_nonneg (S - 11))]
  have hR0 : 0 ≤ R := by positivity
  have hmargin : 0 ≤ 11 * R ^ 2 / 9 - 181 * R - 201 := by
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hR0]
  have hgap : 0 ≤ (2 / 9 * (S - 1) - 1) * R ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - 198) * R +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 201) := by
    have hq := mul_le_mul_of_nonneg_right hquadratic (sq_nonneg R)
    have hl := mul_le_mul_of_nonneg_right hlinear hR0
    linarith only [hmargin, hq, hl, hconstant]
  apply sub_nonneg.mp
  have hmr : (m : ℝ) = (r : ℝ) + s := by exact_mod_cast hm
  unfold higmanExponent
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmr]
  convert hgap using 1
  ring

private theorem mul_odd_twenty_one_order1344_count_le_of_arithmetic {M C r m L N w : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hcount : N ≤ g (2 ^ r) * 2 ^ w)
    (hlow : 10 * r ≤ 7 * m → ((r + 1).choose 3 : ℝ) + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m)
    (hhigh : 7 * m ≤ 10 * r → higmanExponent (r + 1) - (r : ℝ) +
      (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hr : 10 * r ≤ 7 * m
    · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r, hlow hr⟩
    · exact ⟨higmanExponent (r + 1) - (r : ℝ), hpower r (by omega), hhigh (by omega)⟩
  obtain ⟨e, he, hgap⟩ := hcore
  have hb : L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) ≤ g (2 ^ m) :=
    mul_oddPartTwentySeven_weight_le (r := r) (w := w) hm hbudget he hgap
  calc
    _ ≤ L * 2 ^ m * (g (2 ^ r) * 2 ^ w) := Nat.mul_le_mul_left _ hcount
    _ = L * 2 ^ m * (2 ^ w * g (2 ^ r)) := by rw [Nat.mul_comm (g (2 ^ r))]
    _ ≤ L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m))
    _ ≤ _ := hb

/-- With fifteen exponents of room above the core, two unrestricted
generator actions and the relative Hall transitions fit the allowance. -/
theorem mul_odd_twenty_one_order1344_two_generator_count_le {M C r m L N : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hrs : r + 15 ≤ m)
    (hcount : N ≤ g (2 ^ r) * 2 ^ (2 * r * r + 260 * r + 267)) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have hsum : m = r + (m - r) := (Nat.add_sub_of_le (by omega : r ≤ m)).symm
  apply mul_odd_twenty_one_order1344_count_le_of_arithmetic hpower hm hM hbudget hcount
  · intro hr
    exact higmanExponent_odd_twenty_one_order1344_robust_low_from_256 hm hr le_rfl
  · intro hr
    exact higmanExponent_odd_twenty_one_order1344_two_generator_high_from_256 hsum hm hr (by omega)

/-- One unrestricted generator action fits for every order below the cutoff. -/
theorem mul_odd_twenty_one_order1344_one_generator_count_le {M C r m L N : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ r * 1344 < 2 ^ m)
    (hcount : N ≤ g (2 ^ r) * 2 ^ (r * r + 196 * r + 201)) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have hrs : r + 11 ≤ m := by
    have h := (Nat.mul_le_mul_left (2 ^ r) (by decide : (2 : ℕ) ^ 10 ≤ 1344)).trans_lt hn
    rw [← pow_add] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hsum : m = r + (m - r) := (Nat.add_sub_of_le (by omega : r ≤ m)).symm
  apply mul_odd_twenty_one_order1344_count_le_of_arithmetic hpower hm hM hbudget hcount
  · intro hr
    apply higmanExponent_odd_twenty_one_order1344_robust_low_from_256 hm hr
    rw [Nat.mul_assoc, two_mul]
    omega
  · intro hr
    exact higmanExponent_odd_twenty_one_order1344_one_generator_high_from_256 hsum hm hr (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_order1344_two_generator_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_order1344_two_generator_count_le

/-- info: 'Erdos1160.mul_odd_twenty_one_order1344_one_generator_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_order1344_one_generator_count_le
