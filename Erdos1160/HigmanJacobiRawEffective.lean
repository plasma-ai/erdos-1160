module

public import Erdos1160.Hypotheses
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem raw_rank_two_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + n - d - 1 - (d - 2) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 51 * n / 8 - 7 / 2 := by
  let e := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg e)
  have h₂ := mul_nonneg hn (sq_nonneg (e + 9 / 2))
  have h₃ := sq_nonneg (e - 1)
  dsimp only [e] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

private theorem raw_rank_one_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 2 * (n - d - 1) + 1 - (d - 1) * (d - 2) ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 145 * n / 24 - 17 / 6 := by
  let e := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg e)
  have h₂ := mul_nonneg hn (sq_nonneg (e + 9 / 2))
  have h₃ := sq_nonneg (e - 1 / 3)
  dsimp only [e] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

private theorem cast_triangular (d : ℕ) :
    (↑(d * (d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
  have h := congrArg (fun x : ℕ => (x : ℝ))
    (show 2 * (d * (d + 1) / 2) = d * (d + 1) by omega)
  push_cast at h
  linarith

private theorem nat_sub_add_le_effective {n A B : ℕ} (hn : 256 ≤ n)
    (h : (A : ℝ) - B + (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n) :
    (↑(A - B : ℕ) : ℝ) + (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  by_cases hAB : B ≤ A
  · rwa [Nat.cast_sub hAB]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hAB), Nat.cast_zero, zero_add]
    have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n : ℝ))
    have h₂ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
    unfold higmanExponent
    push_cast
    nlinarith only [hn', h₁, h₂]

/-- The direct count for at least two active rows has room for summing all layer dimensions
and ranks in the effective range. -/
theorem raw_rank_two_exponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 1 = n) :
    (↑((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  apply nat_sub_add_le_effective hn
  push_cast
  rw [cast_triangular, Nat.cast_sub hd]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 1 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  rw [hk]
  have h := raw_rank_two_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', h₁]

/-- The direct rank-one count with two sets of Jacobi-size constraints has room for summing all
layer dimensions and ranks, even with an extra binary functional in the code. -/
theorem raw_rank_one_exponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 1 = n) :
    (↑((k + 1) * (d * (d + 1) / 2) + 2 * k + 1 - 2 * (d - 1).choose 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  apply nat_sub_add_le_effective hn
  push_cast
  rw [cast_triangular, Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ d by omega)]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 1 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  rw [hk]
  have h := raw_rank_one_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', h₁]

/-- The outer factor for the two layer indices fits inside the exponent allowance. -/
theorem raw_rank_index_overhead_le (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 *
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - (2 * (n : ℝ) + 10)) ≤
        (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  calc
    _ ≤ (2 : ℝ) ^ (n * 2 : ℕ) * (2 : ℝ) ^ A := by
      rw [pow_mul]
      gcongr
    _ = (2 : ℝ) ^ (2 * (n : ℝ) + A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold A
      linarith

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.raw_rank_two_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_rank_two_exponent_le_effective

/-- info: 'Erdos1160.Higman.raw_rank_one_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_rank_one_exponent_le_effective

/-- info: 'Erdos1160.Higman.raw_rank_index_overhead_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_rank_index_overhead_le
