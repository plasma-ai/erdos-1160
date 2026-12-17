module

public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic
public import Erdos1160.Hypotheses

import Erdos1160.HigmanJacobiOrderEightArithmetic
import Erdos1160.HigmanJacobiTriples
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem jacobi_saving_succ {d r : ℕ} (hr : r + 1 ≤ d) :
    d.choose 3 - (d - (r + 1)).choose 3 =
      (d.choose 3 - (d - r).choose 3) + (d - (r + 1)).choose 2 := by
  have hChoose : (d - r).choose 3 = (d - (r + 1)).choose 2 + (d - (r + 1)).choose 3 := by
    rw [show d - r = (d - (r + 1)) + 1 by omega, Nat.choose_succ_succ']
  have hmono : (d - r).choose 3 ≤ d.choose 3 := Nat.choose_le_choose _ (Nat.sub_le ..)
  omega

/-- Seven active rows impose the indicated quadratic number of Jacobi constraints. -/
theorem cast_jacobi_saving_seven {d : ℕ} (hd : 7 ≤ d) :
    (↑(d.choose 3 - (d - 7).choose 3 : ℕ) : ℝ) =
      7 / 2 * (d : ℝ) ^ 2 - 63 / 2 * (d : ℝ) + 84 := by
  have hd₄ : 4 ≤ d := by omega
  have hd₅ : 5 ≤ d := by omega
  have hd₆ : 6 ≤ d := by omega
  have h₅ : d.choose 3 - (d - 5).choose 3 =
      (d.choose 3 - (d - 4).choose 3) + (d - 5).choose 2 :=
    jacobi_saving_succ (r := 4) hd₅
  have h₆ : d.choose 3 - (d - 6).choose 3 =
      (d.choose 3 - (d - 5).choose 3) + (d - 6).choose 2 :=
    jacobi_saving_succ (r := 5) hd₆
  have h₇ : d.choose 3 - (d - 7).choose 3 =
      (d.choose 3 - (d - 6).choose 3) + (d - 7).choose 2 :=
    jacobi_saving_succ (r := 6) hd
  rw [h₇, h₆, h₅]
  simp only [Nat.cast_add, cast_jacobi_saving_four hd₄, Nat.cast_choose_two,
    Nat.cast_sub hd₅, Nat.cast_sub hd₆, Nat.cast_sub hd, Nat.cast_ofNat]
  ring

private theorem order_sixteen_high_quadratic_saving {n d : ℝ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 3 * d * (n - d - 4) + 4 * (n - d - 4) -
      (7 / 2 * d ^ 2 - 63 / 2 * d + 84) ≤
        2 * n ^ 3 / 27 - 7 * n ^ 2 / 9 + 523 * n / 8 - 10239 / 112 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 35 / 2))
  have h₃ := sq_nonneg (u - 31 / 28)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- The rank-seven Jacobi saving pays for the three other action arrays and
both rank indices in the elementary order-sixteen third layer. -/
theorem raw_order_sixteen_high_exponent_le_effective {n d k : ℕ}
    (hn : 124 ≤ n) (hd : 7 ≤ d) (hk : 7 ≤ k) (hdk : d + k + 4 = n) :
    (centralThirdLayerSixteenRankSevenExponent d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hd hk
  have hs₁ : d.choose 3 - (d - 7).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + 4) * (d * (d + 1) / 2) + 3 * d * k + 4 * k := by
    rw [Nat.add_mul]
    omega
  unfold centralThirdLayerSixteenRankSevenExponent
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, cast_jacobi_saving_seven hd]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - 4 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  rw [hk']
  have h := order_sixteen_high_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (124 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', h₁]

/-- The rank-seven central elementary order-sixteen profile fits its
effective tail allocation from exponent 256. -/
theorem gWith_highScalarSixteenThirdLayer_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  have hA : 0 ≤ A := by
    have h := raw_order_sixteen_high_exponent_le_effective (n := n) (d := 7) (k := n - 11)
      (by omega) (by decide) (by omega) (by omega)
    exact (by positivity : (0 : ℝ) ≤ centralThirdLayerSixteenRankSevenExponent 7 (n - 11)).trans h
  have hcount := gWith_highScalarSixteenThirdLayer_le_of_profile_bound n E
    (fun d k hdk hd hk => Nat.le_floor
      (raw_order_sixteen_high_exponent_le_effective (by omega) hd hk hdk))
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) ≤ 2 ^ (2 * n + E) := by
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

/-- info: 'Erdos1160.Higman.raw_order_sixteen_high_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_order_sixteen_high_exponent_le_effective

/-- info: 'Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_effective
