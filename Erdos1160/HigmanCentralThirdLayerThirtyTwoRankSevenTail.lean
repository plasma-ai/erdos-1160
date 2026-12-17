module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarChart
public import Erdos1160.Hypotheses

import all Erdos1160.HigmanChooseThreeCast
import Erdos1160.HigmanJacobiTriples
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The effective rank-seven count for the central elementary third layer of order 32
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem cast_rankSeven_jacobi_saving {d : ℕ} (hd : 7 ≤ d) :
    (↑(d.choose 3 - (d - 7).choose 3 : ℕ) : ℝ) =
      7 / 2 * (d : ℝ) ^ 2 - 63 / 2 * (d : ℝ) + 84 := by
  rw [Nat.cast_sub (Nat.choose_le_choose 3 (Nat.sub_le _ _)),
    cast_choose_three, cast_choose_three, Nat.cast_sub hd, Nat.cast_ofNat]
  ring

private theorem rankSeven_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 4 * d * (n - d - 5) + 5 * (n - d - 5) -
      (7 / 2 * d ^ 2 - 63 / 2 * d + 84) ≤
        2 * n ^ 3 / 27 - 5 * n ^ 2 / 9 + 531 * n / 8 - 13783 / 128 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 37 / 2))
  have h₃ := sq_nonneg (u - 13 / 32)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- Seven active rows of the first scalar action pay for all four other
action arrays and both profile indices in the effective count. -/
theorem thirtyTwoRankSevenExponent_le_effective {n d k : ℕ}
    (hn : 210 ≤ n) (hd : 7 ≤ d) (hk : 7 ≤ k) (hdk : d + k + 5 = n) :
    (centralElementaryThirdLayerScalarExponent 4 7 d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hd hk
  have hs₁ : d.choose 3 - (d - 7).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k := by
    rw [Nat.add_mul]
    omega
  change (↑((k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k -
    (d.choose 3 - (d - 7).choose 3) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, cast_rankSeven_jacobi_saving hd]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - 5 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  rw [hk']
  have h := rankSeven_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (210 : ℝ) ≤ n := by exact_mod_cast hn
  have hmargin := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', hmargin]

/-- The rank-seven family uses one part in 1024 of the effective count. -/
theorem gWith_thirtyTwoRankSevenThirdLayer_le_effective (n : ℕ) (hn : 210 ≤ n) :
    (gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 7) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  have hA : 0 ≤ A := by
    have h := thirtyTwoRankSevenExponent_le_effective (n := n) (d := 7) (k := n - 12)
      hn (by decide) (by omega) (by omega)
    exact (by positivity : (0 : ℝ) ≤ centralElementaryThirdLayerScalarExponent 4 7 7 (n - 12)).trans h
  have hcount := gWith_centralElementaryThirdLayerScalarAtLeast_le_of_profile_bound
    (t := 4) (q := 7) (by decide) n E
    (fun d k hdk hd hk => Nat.le_floor (thirtyTwoRankSevenExponent_le_effective hn hd hk hdk))
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 7) (2 ^ n) ≤ 2 ^ (2 * n + E) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp [A] at hfloor
      linarith)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoRankSevenExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoRankSevenExponent_le_effective

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoRankSevenThirdLayer_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoRankSevenThirdLayer_le_effective
