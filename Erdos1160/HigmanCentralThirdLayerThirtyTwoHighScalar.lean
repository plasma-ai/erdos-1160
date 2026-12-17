module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarChart
public import Erdos1160.HigmanThirtyTwoHighScalarArithmetic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High scalar rank in the central elementary third layer of order 32
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The rank-ten profile fits the finite group-count table with
112 bits of slack. -/
theorem gWith_highScalarThirtyTwoThirdLayer_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 10) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 112) := by
  let B := 2 * Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 112)
  have hE (d k : ℕ) (hdk : d + k + (4 + 1) = n) (hd : 10 ≤ d) (hk : 10 ≤ k) :
      centralElementaryThirdLayerScalarExponent 4 10 d k ≤ E := by
    change thirtyTwoRankTenExponent d k ≤ E
    have h := thirtyTwoRankTenExponent_le_finite hlo hhi hdk hd hk
    dsimp [E, B]
    omega
  have hB : B + 112 ≤ twoGroupBound n / 4 := by
    have h := thirtyTwoRankTenExponent_le_finite hlo hhi (d := 10) (k := n - 15)
      (by omega) (by decide) (by omega)
    dsimp [B]
    omega
  have hcard : (n + 1) ^ 2 ≤ 2 ^ B := by
    rw [show B = Nat.clog 2 (n + 1) * 2 by exact Nat.mul_comm _ _, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ E :=
      gWith_centralElementaryThirdLayerScalarAtLeast_le_of_profile_bound (by decide) n E hE
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

/-- The rank-ten profile contributes at most one part in 1024 of the
effective count scale. -/
theorem gWith_highScalarThirtyTwoThirdLayer_le_effective (n : ℕ) (hn : 132 ≤ n) :
    (gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 10) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  have hA : 0 ≤ A := by
    have h := thirtyTwoRankTenExponent_le_effective (n := n) (d := 10) (k := n - 15)
      hn (by decide) (by omega) (by omega)
    exact (by positivity : (0 : ℝ) ≤ thirtyTwoRankTenExponent 10 (n - 15)).trans h
  have hcount := gWith_centralElementaryThirdLayerScalarAtLeast_le_of_profile_bound
    (t := 4) (q := 10) (by decide) n E
    (fun d k hdk hd hk => Nat.le_floor (thirtyTwoRankTenExponent_le_effective hn hd hk hdk))
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 10) (2 ^ n) ≤
      2 ^ (2 * n + E) := by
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

/-- info: 'Erdos1160.Higman.gWith_highScalarThirtyTwoThirdLayer_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highScalarThirtyTwoThirdLayer_le_finite

/-- info: 'Erdos1160.Higman.gWith_highScalarThirtyTwoThirdLayer_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highScalarThirtyTwoThirdLayer_le_effective
