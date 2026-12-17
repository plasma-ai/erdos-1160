module

public import Erdos1160.BinaryGLThreePart
public import Erdos1160.Hypotheses

import Mathlib.Tactic.Linarith

/-!
# The fixed-square lift weight for mixed extensions over class-two kernels

The fixed-square lift count has a uniform exponent bound over the reflection ranks.
-/

@[expose] public section

namespace Erdos1160

private theorem rank_add_one_le_two_pow {n d : ℕ} (hn : 512 ≤ n) (hd : d ≤ n) :
    d + 1 ≤ 2 ^ (n / 32) := by
  let k := n / 32
  have hk : 16 ≤ k := by dsimp only [k]; omega
  calc
    d + 1 ≤ 32 * (k + 1) := by dsimp only [k]; omega
    _ ≤ 64 * (k - 5) := by omega
    _ ≤ 64 * 2 ^ (k - 6) := Nat.mul_le_mul_left _ (by
      have hp := Nat.lt_two_pow_self (n := k - 6)
      omega)
    _ = 2 ^ k := by rw [show 64 = (2 : ℕ) ^ 6 by decide, ← pow_add, show 6 + (k - 6) = k by omega]

/-- The reflection rank contributes at most the square of the sum of the
kernel exponent and its rank, divided by eight. -/
theorem mixed_class_two_fixed_square_lift_rank_exponent_le {n d r : ℕ}
    (hd : d ≤ n) (hr : r ≤ d) :
    2 * r * (d - r) + (d - r) * (n - d) ≤ (n + d) ^ 2 / 8 := by
  have hq : 8 * (2 * (r : ℝ) * ((d - r : ℕ) : ℝ) +
      ((d - r : ℕ) : ℝ) * ((n - d : ℕ) : ℝ)) ≤ ((n : ℝ) + d) ^ 2 := by
    push_cast [Nat.cast_sub hr, Nat.cast_sub hd]
    nlinarith only [sq_nonneg ((n : ℝ) - 3 * (d : ℝ) + 4 * (r : ℝ))]
  have hnq : 8 * (2 * r * (d - r) + (d - r) * (n - d)) ≤ (n + d) ^ 2 := by
    exact_mod_cast hq
  omega

private def mixedClassTwoFixedSquareLiftExponent (n d : ℕ) : ℕ :=
  (n + d) ^ 2 / 8 + 2 * d + n + 2 + n / 32

private theorem mixed_class_two_fixed_square_lift_exponent_le {n d : ℕ}
    (hn : 512 ≤ n) (hrank : 40 * d ≤ 33 * n) :
    (mixedClassTwoFixedSquareLiftExponent n d : ℝ) + 11 * (n : ℝ) ≤
      higmanExponent (n + 3) - higmanExponent (n + 1) := by
  have hnr : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hrd : 40 * (d : ℝ) ≤ 33 * (n : ℝ) := by exact_mod_cast hrank
  have hquad : ((n : ℝ) + d) ^ 2 ≤ (73 / 40 * (n : ℝ)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hrd]
  have hfloor : (((n + d) ^ 2 / 8 : ℕ) : ℝ) * 8 ≤ ((n : ℝ) + d) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self ((n + d) ^ 2) 8
  have hlog : ((n / 32 : ℕ) : ℝ) * 32 ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n 32
  have hbudget : (mixedClassTwoFixedSquareLiftExponent n d : ℝ) + 11 * (n : ℝ) ≤
      5329 / 12800 * (n : ℝ) ^ 2 + 2189 / 160 * (n : ℝ) + 2 := by
    unfold mixedClassTwoFixedSquareLiftExponent
    push_cast
    nlinarith only [hquad, hfloor, hlog, hrd]
  have hp := mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sub_nonneg.mpr hnr)
  refine hbudget.trans ?_
  unfold higmanExponent
  push_cast
  nlinarith only [hp, hnr]

/-- The fixed-square lift weight, already maximized over reflection ranks,
fits the Higman gap with an exponent saving of `11 * n`. -/
theorem mixed_class_two_fixed_square_lift_weight_le {n d s : ℕ} (hn : 512 ≤ n)
    (hrank : 40 * d ≤ 33 * n) (hs : s ≤ d) :
    ((((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 11 * (n : ℝ)) := by
  have hd : d ≤ n := by omega
  have hrot : (3 ^ s - 1) / 2 ≤ (2 : ℕ) ^ (2 * d) := by
    rw [pow_mul]
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 3) hs).trans
        (Nat.pow_le_pow_left (by decide : 3 ≤ (2 : ℕ) ^ 2) d))
  have hpow :
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) ≤
        (2 : ℕ) ^ mixedClassTwoFixedSquareLiftExponent n d := by
    calc
      _ ≤ (2 : ℕ) ^ (2 * d) * (4 * 2 ^ (n / 32) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) :=
        Nat.mul_le_mul hrot (by gcongr; exact rank_add_one_le_two_pow hn hd)
      _ = (2 : ℕ) ^ ((n + d) ^ 2 / 8) * 2 ^ (2 * d) * 2 ^ n * 2 ^ 2 * 2 ^ (n / 32) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, mixedClassTwoFixedSquareLiftExponent]
  calc
    _ ≤ (2 : ℝ) ^ (mixedClassTwoFixedSquareLiftExponent n d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mixed_class_two_fixed_square_lift_exponent_le hn hrank])

/-- The exact reflection-rank weight with the three-part of the binary linear
group as its rotation parameter. -/
theorem mixed_class_two_fixed_square_lift_rank_weight_le {n d r : ℕ} (hn : 512 ≤ n)
    (hrank : 40 * d ≤ 33 * n) (hr : r ≤ d) :
    let s := (Higman.glCard d).factorization 3
    ((((3 ^ s - 1) / 2) *
      (4 * (d + 1) * 2 ^ (2 * r * (d - r) + (d - r) * (n - d)) * 2 ^ n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 11 * (n : ℝ)) := by
  dsimp only
  have hd : d ≤ n := by omega
  refine le_trans ?_ (mixed_class_two_fixed_square_lift_weight_le hn hrank
    (Higman.factorization_glCard_three_le d))
  exact_mod_cast Nat.mul_le_mul_left ((3 ^ (Higman.glCard d).factorization 3 - 1) / 2)
    (Nat.mul_le_mul_right (2 ^ n) (Nat.mul_le_mul_left (4 * (d + 1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (mixed_class_two_fixed_square_lift_rank_exponent_le hd hr))))

end Erdos1160

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_rank_exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_rank_exponent_le

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_weight_le

/-- info: 'Erdos1160.mixed_class_two_fixed_square_lift_rank_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_fixed_square_lift_rank_weight_le
