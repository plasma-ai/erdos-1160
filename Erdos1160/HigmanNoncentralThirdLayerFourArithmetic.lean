module

public import Erdos1160.Hypotheses

import Erdos1160.HigmanJacobiRankThreeArithmetic
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem noncentral_four_rank_three_quadratic_saving {n d : ℝ}
    (hn : 256 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + d * (n - d - 2) +
      (n - d - 2) * (n - d - 3) / 2 + 2 * (n - d - 2) + d + 1 -
      (3 * d ^ 2 - 15 * d + 20) / 2 ≤
        2 * n ^ 3 / 27 - 5 * n ^ 2 / 18 + 163 * n / 16 - 51 / 10 := by
  let u := d - 2 * n / 3
  have hn₀ : 0 ≤ n := by linarith only [hn]
  have h₃ := sq_nonneg (u - 7 / 5)
  by_cases hd₁ : n / 3 ≤ d
  · have h₁ := mul_nonneg (sub_nonneg.mpr hd₁) (sq_nonneg u)
    have h₂ := mul_nonneg hn₀ (sq_nonneg (u + 17 / 4))
    dsimp only [u] at h₁ h₂ h₃
    nlinarith only [h₁, h₂, h₃]
  · have hu : u ≤ -17 := by dsimp only [u]; linarith only [hn, hd₁]
    have hu₀ : u ≤ 0 := by linarith only [hu]
    have hu₁ : u + 17 ≤ 0 := by linarith only [hu]
    have h₁ := mul_nonneg hd (sq_nonneg u)
    have h₂ := mul_nonneg hn₀ (mul_nonneg_of_nonpos_of_nonpos hu₀ hu₁)
    dsimp only [u] at h₁ h₂ h₃
    nlinarith only [h₁, h₂, h₃, hn₀]

/-- A normalized pairing of rank at least three leaves room for the lower
commutators, the third-layer action, and both chart indices. -/
theorem raw_noncentral_four_high_exponent_le_effective {n d k r : ℕ}
    (hn : 256 ≤ n) (hr : 3 ≤ r) (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + 2 = n) :
    (↑((k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 -
      (d.choose 3 - (d - r).choose 3) : ℕ) : ℝ) + (2 * (n : ℝ) + 10) ≤
        higmanExponent (n + 1) - n := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs₁ : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 := by
    rw [Nat.add_mul]
    omega
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, Nat.cast_choose_two]
  push_cast
  have hsub : (d - r).choose 3 ≤ (d - 3).choose 3 :=
    Nat.choose_le_choose 3 (Nat.sub_le_sub_left hr d)
  have hcast : (↑(d.choose 3 - (d - 3).choose 3 : ℕ) : ℝ) ≤
      (↑(d.choose 3 - (d - r).choose 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hsub _)
  rw [cast_jacobi_saving_three (hr.trans hrd)] at hcast
  have hk : (k : ℝ) = (n : ℝ) - d - 2 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  rw [hk]
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h := noncentral_four_rank_three_quadratic_saving hn' (show (0 : ℝ) ≤ d by positivity)
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hcast, hn', h₁]

private theorem noncentral_four_low_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 8 * (n - 2) + 8 - (d - 3) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 123 * n / 8 - 11 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have h₃ := sq_nonneg (u - 2)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- In the lower-rank cases, a quadratic saving of `(d-3)^2` pays for
linear relator overhead and three chart indices. -/
theorem raw_noncentral_four_low_exponent_le_effective {n d k a : ℕ}
    (hn : 256 ≤ n) (hdk : d + k + 2 = n) (ha : a ≤ 8 * (d + k) + 8) :
    (↑((k + 2) * (d * (d + 1) / 2) + a - (d - 3) ^ 2 : ℕ) : ℝ) +
      (3 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hs : (d - 3) ^ 2 ≤ (k + 2) * (d * (d + 1) / 2) + a := by
    calc
      _ ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
      _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left d (by omega)
      _ = 2 * (d * (d + 1) / 2) := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
      _ ≤ _ := by rw [Nat.add_mul]; omega
  rw [Nat.cast_sub hs]
  push_cast
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  have hsave : ((d : ℝ) - 3) ^ 2 ≤ (↑(d - 3 : ℕ) : ℝ) ^ 2 + 9 := by
    by_cases hd : 3 ≤ d
    · rw [Nat.cast_sub hd]
      push_cast
      linarith
    · have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hd)
      have h := mul_nonneg (show (0 : ℝ) ≤ d by positivity) (sub_nonneg.mpr hd')
      nlinarith only [h, hd', sq_nonneg (↑(d - 3 : ℕ) : ℝ)]
  have hk : (k : ℝ) = (n : ℝ) - d - 2 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  have ha' : (a : ℝ) ≤ 8 * ((d : ℝ) + (k : ℝ)) + 8 := by exact_mod_cast ha
  rw [hk] at ha' ⊢
  have h := noncentral_four_low_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hsave, ha', hn', h₁]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.raw_noncentral_four_high_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_noncentral_four_high_exponent_le_effective

/-- info: 'Erdos1160.Higman.raw_noncentral_four_low_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_noncentral_four_low_exponent_le_effective
