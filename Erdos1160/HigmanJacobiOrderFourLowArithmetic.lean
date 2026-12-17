module

public import Erdos1160.Hypotheses
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem order_four_low_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 2 * (n - d - 2) + 4 * (n - 2) - (d - 2) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 257 * n / 24 - 46 / 3 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have h₃ := sq_nonneg (u - 2 / 3)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- A quadratic Jacobi saving suffices even when both scalar action matrices are encoded
by factorizations through a binary space of dimension two. -/
theorem raw_order_four_low_exponent_le_effective {n d k a : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 2 = n) (ha : a ≤ 4 * (d + k)) :
    (↑((k + 2) * (d * (d + 1) / 2) + 2 * k + a - (d - 2) ^ 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hs : (d - 2) ^ 2 ≤ (k + 2) * (d * (d + 1) / 2) + 2 * k + a := by
    calc
      _ ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
      _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left d (by omega)
      _ = 2 * (d * (d + 1) / 2) := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
      _ ≤ _ := by rw [Nat.add_mul]; omega
  rw [Nat.cast_sub hs]
  push_cast
  rw [Nat.cast_div_charZero hdiv, Nat.cast_sub hd]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 2 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  have ha' : (a : ℝ) ≤ 4 * ((d : ℝ) + (k : ℝ)) := by exact_mod_cast ha
  rw [hk] at ha' ⊢
  have h := order_four_low_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, ha', hn', h₁]

/-- One normalized scalar pairing of rank two leaves enough room for the other scalar action
matrix and the two layer indices. -/
theorem raw_order_four_rank_two_exponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 2 = n) :
    (↑((k + 2) * (d * (d + 1) / 2) + 2 * k + 2 * (d + k) - (d - 2) ^ 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n :=
  raw_order_four_low_exponent_le_effective hn hd hdk (by omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.raw_order_four_low_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_order_four_low_exponent_le_effective

/-- info: 'Erdos1160.Higman.raw_order_four_rank_two_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_order_four_rank_two_exponent_le_effective
