module

public import Erdos1160.Hypotheses

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective budget for all central order-sixteen layers of scalar rank two
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem rank_two_polynomial_le {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 4 * (n - d - 4) + 6 * (n - 4) - (d - 2) ^ 2 ≤
      2 / 27 * n ^ 3 - 1 / 3 * n ^ 2 + 107 / 8 * n - 44 := by
  let u := d - 2 * n / 3
  have ha := mul_nonneg hd (sq_nonneg u)
  have hb := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have hc := sq_nonneg u
  dsimp only [u] at ha hb hc
  nlinarith only [ha, hb, hc]

/-- The rank-two diagonal Jacobi saving alone fits the effective allowance
for central order-sixteen layers with rank-two action arrays. -/
theorem sixteenRankTwoExponent_le_effective {n d k a : ℕ} (hn : 256 ≤ n) (hd : 2 ≤ d)
    (hdk : d + k + 4 = n) (ha : a ≤ 6 * (d + k)) :
    (↑((k + 4) * (d * (d + 1) / 2) + 4 * k + a - (d - 2) ^ 2 : ℕ) : ℝ) +
      (2 * (n : ℝ) + 16) ≤ higmanExponent (n + 1) - n := by
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hs : (d - 2) ^ 2 ≤ (k + 4) * (d * (d + 1) / 2) + 4 * k + a := calc
    _ ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
    _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left d (Nat.le_succ d)
    _ = 2 * (d * (d + 1) / 2) := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
    _ ≤ _ := by rw [Nat.add_mul]; omega
  rw [Nat.cast_sub hs]
  push_cast
  rw [Nat.cast_div_charZero hdiv, Nat.cast_sub hd]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 4 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  have ha' : (a : ℝ) ≤ 6 * ((d : ℝ) + k) := by exact_mod_cast ha
  rw [hk] at ha' ⊢
  have h := rank_two_polynomial_le (show (0 : ℝ) ≤ n by positivity) (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn'' := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, ha', hn', hn'']

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoExponent_le_effective
