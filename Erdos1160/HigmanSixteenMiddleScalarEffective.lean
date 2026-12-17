module

public import Erdos1160.Hypotheses

import Erdos1160.HigmanJacobiRankThreeArithmetic
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective budgets for central order-sixteen layers with bounded scalar ranks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem middle_scalar_polynomial_le {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 4 * (n - d - 4) + 18 * (n - 4) -
      (3 * d ^ 2 - 15 * d + 20) / 2 ≤
        2 / 27 * n ^ 3 - 5 / 9 * n ^ 2 + 251 / 8 * n - 3087 / 32 := by
  let u := d - 2 * n / 3
  have ha := mul_nonneg hd (sq_nonneg u)
  have hb := mul_nonneg hn (sq_nonneg (u + 13 / 2))
  have hc := sq_nonneg (u - 7 / 8)
  dsimp only [u] at ha hb hc
  nlinarith only [ha, hb, hc]

/-- From exponent 256, even the common coefficient bound without the
additional exterior-column saving pays for both layer indices and the chart split. -/
theorem sixteenMiddleScalarExponent_le_effective {n d k r a : ℕ}
    (hn : 256 ≤ n) (hr : 3 ≤ r) (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + 4 = n)
    (ha : a ≤ 18 * (d + k)) :
    (↑((k + 4) * (d * (d + 1) / 2) + 4 * k + a - (d.choose 3 - (d - r).choose 3) : ℕ) : ℝ) +
      (2 * (n : ℝ) + 16) ≤ higmanExponent (n + 1) - n := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs' : k * (d * (d + 1) / 2) ≤ (k + 4) * (d * (d + 1) / 2) + 4 * k + a := by
    rw [Nat.add_mul]
    omega
  have hsub : (d - r).choose 3 ≤ (d - 3).choose 3 :=
    Nat.choose_le_choose 3 (Nat.sub_le_sub_left hr d)
  have hcast : (↑(d.choose 3 - (d - 3).choose 3 : ℕ) : ℝ) ≤
      (↑(d.choose 3 - (d - r).choose 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hsub _)
  rw [cast_jacobi_saving_three (hr.trans hrd)] at hcast
  rw [Nat.cast_sub (hs.trans hs')]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  have hk : (k : ℝ) = (n : ℝ) - d - 4 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  have ha' : (a : ℝ) ≤ 18 * ((d : ℝ) + k) := by exact_mod_cast ha
  rw [hk] at ha' ⊢
  have h := middle_scalar_polynomial_le (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn'' := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hcast, ha', hn', hn'']

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenMiddleScalarExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenMiddleScalarExponent_le_effective
