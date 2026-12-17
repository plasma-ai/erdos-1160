module

public import Erdos1160.HigmanClassTwoGeometric
public import Erdos1160.HigmanClassTwoTailPolynomial
public import Erdos1160.HigmanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem triangular_cast_eq (d : ℕ) :
    ((d * (d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) * (d + 1) / 2 := by
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
  have he : d * (d + 1) / 2 = q := by omega
  rw [he]
  have h : (d : ℝ) * (d + 1) = (q : ℝ) + q := by exact_mod_cast hq
  linarith

private theorem quarter_cast_le (d : ℕ) :
    ((d * (d + 2) / 4 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 4 + d / 2 := by
  have h : ((d * (d + 2) / 4 : ℕ) : ℝ) * 4 ≤ (d : ℝ) * (d + 2) := by
    exact_mod_cast Nat.div_mul_le_self (d * (d + 2)) 4
  nlinarith only [h]

private theorem two_pow_cast_le (e : ℕ) (r : ℝ) (h : (e : ℝ) ≤ r) : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ r := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The class-two part satisfies the effective tail exponent for every `n ≥ 256`. -/
theorem central_elementary_square_count_le_tail {n : ℕ} (hn : 256 ≤ n) :
    (gWith (fun G => HasCentralElementarySquares G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  rw [central_elementary_square_count_eq_invariantKernelSum, Nat.cast_sum]
  apply sum_quadratic_burnside_bounds_le hn
  intro d hd
  let k := n - d
  let D := d * (d + 1) / 2
  let F := quadraticInvariantKernelSum d k / glCard d
  have hkcast : (k : ℝ) = (n : ℝ) - d := Nat.cast_sub hd
  have hDcast : (D : ℝ) = (d : ℝ) * (d + 1) / 2 := triangular_cast_eq d
  by_cases hk : 4 ≤ k
  · rw [ite_eq_left hk]
    have hD : d * d ≤ k * D := by
      have h₄ : d * d ≤ 4 * D := by
        have hR : (d : ℝ) * d ≤ 4 * (D : ℝ) := by
          rw [hDcast]
          nlinarith only [show 0 ≤ (d : ℝ) from by positivity, sq_nonneg (d : ℝ)]
        exact_mod_cast hR
      exact h₄.trans (Nat.mul_le_mul_right _ hk)
    have he₁ : ((k * D - d * d : ℕ) : ℝ) = ((n : ℝ) - d) * ((d : ℝ) * (d + 1) / 2) - (d : ℝ) ^ 2 := by
      rw [Nat.cast_sub hD, Nat.cast_mul, Nat.cast_mul, hkcast, hDcast, pow_two]
    have he₂ : ((k * (d * (d + 2) / 4) : ℕ) : ℝ) ≤ ((n : ℝ) - d) * ((d : ℝ) ^ 2 / 4 + d / 2) := by
      rw [Nat.cast_mul, ← hkcast]
      exact mul_le_mul_of_nonneg_left (quarter_cast_le d) (by positivity)
    have h : (F : ℝ) ≤ 16 * (d + 1 : ℝ) * (2 : ℝ) ^ (k * D - d * d) +
        d * (2 : ℝ) ^ (k * (d * (d + 2) / 4)) := by
      exact_mod_cast quadraticInvariantKernelSum_div_le_geometric d k hk
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (two_pow_cast_le _ _ he₁.le) (by positivity))
      (mul_le_mul_of_nonneg_left (two_pow_cast_le _ _ he₂) (by positivity)))
  · rw [ite_eq_right hk]
    have h : (F : ℝ) ≤ 4 * (2 : ℝ) ^ (3 * D) := by
      exact_mod_cast quadraticInvariantKernelSum_div_le_geometric_small d k (lt_of_not_ge hk)
    have he : ((3 * D : ℕ) : ℝ) = 3 * ((d : ℝ) * (d + 1) / 2) := by rw [Nat.cast_mul, hDcast]; norm_num
    exact h.trans (mul_le_mul_of_nonneg_left (two_pow_cast_le _ _ he.le) (by norm_num))

/-- The weighted class-two contribution is strictly below the group count two powers later. -/
theorem weighted_central_elementary_square_count_lt_tail {n : ℕ} (hn : 256 ≤ n) :
    2 ^ n * gWith (fun G => HasCentralElementarySquares G) (2 ^ n) < g (2 ^ (n + 2)) := by
  have hnreal : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ : higmanExponent (n + 1) < higmanExponent (n + 2) := by
    unfold higmanExponent
    push_cast
    nlinarith only [hnreal, mul_nonneg (sub_nonneg.mpr hnreal) (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have h : (2 : ℝ) ^ n * (gWith (fun G => HasCentralElementarySquares G) (2 ^ n) : ℝ) <
      (g (2 ^ (n + 2)) : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (higmanExponent (n + 1) - n) :=
        mul_le_mul_of_nonneg_left (central_elementary_square_count_le_tail hn) (by positivity)
      _ = (2 : ℝ) ^ higmanExponent (n + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
      _ < (2 : ℝ) ^ higmanExponent (n + 2) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hJ
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_central_elementary_square_count_lt_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_central_elementary_square_count_lt_tail
