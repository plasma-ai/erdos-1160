module

public import Erdos1160.Hypotheses

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The effective exponent for rank-two charts with an exterior column
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two scalar Jacobi constraints and three rank-two arrays give this exponent. -/
def sixteenRankTwoExteriorExponent (d k : ℕ) : ℕ :=
  k * (d * (d + 1) / 2) - (d - 2) ^ 2 - (d - 1).choose 2 +
    4 * (d * (d + 1) / 2) + 4 * k + 6 * (d + k)

private theorem exterior_exponent_polynomial_le {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 4 * (n - d - 4) + 6 * (n - 4) -
      (d - 2) ^ 2 - (d - 1) * (d - 2) / 2 ≤
        2 / 27 * n ^ 3 - 5 / 9 * n ^ 2 + 433 / 24 * n - 1431 / 32 := by
  let u := d - 2 * n / 3
  have ha := mul_nonneg hd (sq_nonneg u)
  have hb := mul_nonneg hn (sq_nonneg (u + 13 / 2))
  have hc := sq_nonneg (u - 3 / 8)
  dsimp only [u] at ha hb hc
  nlinarith only [ha, hb, hc]

/-- The extra independent constraints fit the effective allowance from
exponent 256, including two rank indices and two bits for the chosen action. -/
theorem sixteenRankTwoExteriorExponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hk : 3 ≤ k) (hdk : d + k + 4 = n) :
    (sixteenRankTwoExteriorExponent d k : ℝ) + (2 * (n : ℝ) + 12) ≤ higmanExponent (n + 1) - n := by
  let D := d * (d + 1) / 2
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hD : 2 * D = d * (d + 1) := by
    dsimp only [D]
    rw [Nat.mul_comm 2, Nat.div_mul_cancel hdiv]
  have hSq : (d - 2) ^ 2 ≤ 2 * D := by
    rw [hD]
    exact (Nat.pow_le_pow_left (Nat.sub_le d 2) 2).trans (by
      rw [pow_two]
      exact Nat.mul_le_mul_left d (Nat.le_succ d))
  have hchoose : (d - 1).choose 2 ≤ D := by
    have h := Nat.choose_le_choose 2 (show d - 1 ≤ d + 1 by omega)
    have hD' : (d + 1).choose 2 = D := by
      rw [Nat.choose_two_right, show d + 1 - 1 = d by omega, Nat.mul_comm]
    exact h.trans_eq hD'
  have hs : (d - 2) ^ 2 + (d - 1).choose 2 ≤ k * D := by
    exact (show (d - 2) ^ 2 + (d - 1).choose 2 ≤ 3 * D by omega).trans (Nat.mul_le_mul_right D hk)
  have hs₀ : (d - 2) ^ 2 ≤ k * D := by omega
  have hs₁ : (d - 1).choose 2 ≤ k * D - (d - 2) ^ 2 := by omega
  unfold sixteenRankTwoExteriorExponent
  change (↑(k * D - (d - 2) ^ 2 - (d - 1).choose 2 + 4 * D + 4 * k + 6 * (d + k) : ℕ) : ℝ) + _ ≤ _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hs₁, Nat.cast_sub hs₀,
    Nat.cast_pow, Nat.cast_sub hd, Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ d by omega)]
  dsimp only [D]
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - 4 := by
    have hcast := congrArg (fun m : ℕ => (m : ℝ)) hdk
    push_cast at hcast
    linarith only [hcast]
  rw [hk']
  have h := exterior_exponent_polynomial_le (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn'' := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', hn'']

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoExteriorExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoExteriorExponent_le_effective
