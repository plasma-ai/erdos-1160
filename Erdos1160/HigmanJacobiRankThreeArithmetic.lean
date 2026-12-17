module

public import Erdos1160.Hypotheses
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Three active rows impose a quadratic number of independent Jacobi constraints. -/
theorem cast_jacobi_saving_three {d : ℕ} (hd : 3 ≤ d) :
    (↑(d.choose 3 - (d - 3).choose 3 : ℕ) : ℝ) =
      (3 * (d : ℝ) ^ 2 - 15 * (d : ℝ) + 20) / 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 3 + a = a + 3 by omega, show a + 3 - 3 = a by omega]
  have h₁ : (a + 1).choose 3 = a.choose 2 + a.choose 3 :=
    Nat.choose_succ_succ' a 2
  have h₂ : (a + 2).choose 3 = (a + 1).choose 2 + (a + 1).choose 3 :=
    Nat.choose_succ_succ' (a + 1) 2
  have h₃ : (a + 3).choose 3 = (a + 2).choose 2 + (a + 2).choose 3 :=
    Nat.choose_succ_succ' (a + 2) 2
  rw [h₃, h₂, h₁, show
      (a + 2).choose 2 + ((a + 1).choose 2 + (a.choose 2 + a.choose 3)) - a.choose 3 =
        (a + 2).choose 2 + (a + 1).choose 2 + a.choose 2 by omega]
  push_cast
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem rank_three_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + d * (n - d - 2) + 2 * (n - d - 2) -
      (3 * d ^ 2 - 15 * d + 20) / 2 ≤
        2 * n ^ 3 / 27 - n ^ 2 / 3 + 329 * n / 24 - 623 / 48 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 15 / 2))
  have h₃ := sq_nonneg (u - 7 / 12)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- With a central elementary third layer of order four, a scalar pairing of rank at least three
leaves enough room in the direct coefficient count for both layer indices. -/
theorem raw_rank_three_exponent_le_effective {n d k r : ℕ}
    (hn : 256 ≤ n) (hr : 3 ≤ r) (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + 2 = n) :
    (↑((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k -
      (d.choose 3 - (d - r).choose 3) : ℕ) : ℝ) + (2 * (n : ℝ) + 10) ≤
        higmanExponent (n + 1) - n := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs₁ : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤ (k + 2) * (d * (d + 1) / 2) + d * k + 2 * k := by
    rw [Nat.add_mul]
    omega
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv]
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
    linarith
  rw [hk]
  have h := rank_three_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hcast, hn', h₁]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.cast_jacobi_saving_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.cast_jacobi_saving_three

/-- info: 'Erdos1160.Higman.raw_rank_three_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_rank_three_exponent_le_effective
