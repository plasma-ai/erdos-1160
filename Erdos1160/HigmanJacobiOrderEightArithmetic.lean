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

/-- Four active rows impose the indicated quadratic number of Jacobi constraints. -/
theorem cast_jacobi_saving_four {d : ℕ} (hd : 4 ≤ d) :
    (↑(d.choose 3 - (d - 4).choose 3 : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 - 12 * (d : ℝ) + 20 := by
  have hChoose : (d - 3).choose 3 = (d - 4).choose 2 + (d - 4).choose 3 := by
    rw [show d - 3 = (d - 4) + 1 by omega, Nat.choose_succ_succ']
  have hmono : (d - 3).choose 3 ≤ d.choose 3 := Nat.choose_le_choose _ (Nat.sub_le ..)
  have hadd : d.choose 3 - (d - 4).choose 3 =
      (d.choose 3 - (d - 3).choose 3) + (d - 4).choose 2 := by omega
  rw [hadd, Nat.cast_add, cast_jacobi_saving_three (by omega), Nat.cast_choose_two, Nat.cast_sub hd]
  ring

private theorem order_eight_high_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 2 * d * (n - d - 3) + 3 * (n - d - 3) -
      (2 * d ^ 2 - 12 * d + 20) ≤ 2 * n ^ 3 / 27 - n ^ 2 / 3 + 187 * n / 8 - 57 / 2 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 21 / 2))
  have h₃ := sq_nonneg (u - 1 / 3)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

private theorem order_eight_low_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 3 * (n - d - 3) + 6 * (n - 3) - (d - 2) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 313 * n / 24 - 185 / 6 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have h₃ := sq_nonneg (u - 1 / 3)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- In the elementary order-eight third layer, a scalar action of rank at
least four pays for the other two full action arrays and both rank indices. -/
theorem raw_order_eight_high_exponent_le_effective {n d k r : ℕ}
    (hn : 256 ≤ n) (hr : 4 ≤ r) (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + 3 = n) :
    (↑((k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
      (d.choose 3 - (d - r).choose 3) : ℕ) : ℝ) + (2 * (n : ℝ) + 10) ≤
        higmanExponent (n + 1) - n := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs₁ : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤ (k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k := by
    rw [Nat.add_mul]
    omega
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  have hsub : (d - r).choose 3 ≤ (d - 4).choose 3 :=
    Nat.choose_le_choose 3 (Nat.sub_le_sub_left hr d)
  have hcast : (↑(d.choose 3 - (d - 4).choose 3 : ℕ) : ℝ) ≤
      (↑(d.choose 3 - (d - r).choose 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hsub _)
  rw [cast_jacobi_saving_four (hr.trans hrd)] at hcast
  have hk : (k : ℝ) = (n : ℝ) - d - 3 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  rw [hk]
  have h := order_eight_high_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hcast, hn', h₁]

/-- A quadratic saving of `(d-2)^2` leaves room for bounded-rank action
arrays in the elementary order-eight third layer. -/
theorem raw_order_eight_low_exponent_le_effective {n d k a : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 3 = n) (ha : a ≤ 6 * (d + k)) :
    (↑((k + 3) * (d * (d + 1) / 2) + 3 * k + a - (d - 2) ^ 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hs : (d - 2) ^ 2 ≤ (k + 3) * (d * (d + 1) / 2) + 3 * k + a := by
    calc
      _ ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
      _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left d (by omega)
      _ = 2 * (d * (d + 1) / 2) := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
      _ ≤ _ := by rw [Nat.add_mul]; omega
  rw [Nat.cast_sub hs]
  push_cast
  rw [Nat.cast_div_charZero hdiv, Nat.cast_sub hd]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 3 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  have ha' : (a : ℝ) ≤ 6 * ((d : ℝ) + (k : ℝ)) := by exact_mod_cast ha
  rw [hk] at ha' ⊢
  have h := order_eight_low_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, ha', hn', h₁]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.raw_order_eight_high_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_order_eight_high_exponent_le_effective

/-- info: 'Erdos1160.Higman.raw_order_eight_low_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_order_eight_low_exponent_le_effective
