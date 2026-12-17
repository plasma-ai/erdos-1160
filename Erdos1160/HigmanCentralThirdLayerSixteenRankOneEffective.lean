module

public import Erdos1160.HigmanCentralThirdLayerSixteenRankOneCount
public import Erdos1160.Hypotheses
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanJacobiOrderFourLowArithmetic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective bounds for the order-sixteen rank-one third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem square_le_rankOneSaving (d : ℕ) (hd : 2 ≤ d) :
    (d - 2) ^ 2 ≤ 4 * (d - 1).choose 2 := by
  have hmul : 2 * (d - 1).choose 2 = (d - 2) * (d - 1) := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega, Nat.mul_comm (d - 1) (d - 2)]
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (d - 2)
    rw [show d - 2 + 1 = d - 1 by omega] at hq
    omega
  have hs : (d - 2) ^ 2 ≤ (d - 2) * (d - 1) := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem rankOneSaving_le_upperCoordinates (d k : ℕ) (hk : 4 ≤ k) :
    4 * (d - 1).choose 2 ≤ k * (d * (d + 1) / 2) := by
  have hchoose := Nat.choose_le_choose 2 (show d - 1 ≤ d + 1 by omega)
  rw [Nat.choose_two_right (d + 1), Nat.add_sub_cancel, Nat.mul_comm (d + 1) d] at hchoose
  exact (Nat.mul_le_mul_left 4 hchoose).trans (Nat.mul_le_mul_right _ hk)

/-- The common-input chart exponent is bounded by the existing order-four
arithmetic after placing two extra lower coordinates in that comparison. -/
theorem raw_order_sixteen_rankOne_exponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 1 ≤ d) (hk : 4 ≤ k) (hdk : d + k + 4 = n) :
    (centralThirdLayerSixteenRankOneExponent d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  by_cases h₂ : 2 ≤ d
  · let D := d * (d + 1) / 2
    have hsave := square_le_rankOneSaving d h₂
    have hS : 4 * (d - 1).choose 2 ≤ k * D := rankOneSaving_le_upperCoordinates d k hk
    have h := raw_order_four_low_exponent_le_effective (k := k + 2) (a := 2 * k + 12)
      hn h₂ (by omega) (by omega)
    have hN : centralThirdLayerSixteenRankOneExponent d k ≤
        (k + 2 + 2) * D + 2 * (k + 2) + (2 * k + 12) - (d - 2) ^ 2 := by
      change k * D - 4 * (d - 1).choose 2 + 4 * D + 4 * k + 16 ≤ _
      rw [show k + 2 + 2 = k + 4 by omega, Nat.add_mul]
      omega
    have hR : (centralThirdLayerSixteenRankOneExponent d k : ℝ) ≤
        ↑((k + 2 + 2) * D + 2 * (k + 2) + (2 * k + 12) - (d - 2) ^ 2 : ℕ) := by
      exact_mod_cast hN
    dsimp only [D] at hR
    linarith only [h, hR]
  · have hd₁ : d = 1 := by omega
    subst d
    have h := raw_order_four_low_exponent_le_effective (d := 2) (k := k + 1) (a := 9)
      hn (by decide) (by omega) (by omega)
    have hN : centralThirdLayerSixteenRankOneExponent 1 k =
        (k + 1 + 2) * (2 * (2 + 1) / 2) + 2 * (k + 1) + 9 - (2 - 2) ^ 2 := by
      norm_num [centralThirdLayerSixteenRankOneExponent, Nat.choose_two_right]
      omega
    rw [← hN] at h
    linarith only [h]

/-- The rank-one order-sixteen family fits the effective allocation
from exponent 256. -/
theorem gWith_centralThirdLayerSixteenRankOne_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  have hA : 0 ≤ A := by
    have h := raw_order_sixteen_rankOne_exponent_le_effective (d := 2) (k := n - 6)
      hn (by decide) (by omega) (by omega)
    exact (by positivity : (0 : ℝ) ≤ centralThirdLayerSixteenRankOneExponent 2 (n - 6)).trans h
  have hcount := gWith_centralThirdLayerSixteenRankOne_le_of_profile_bound n E
    (fun d k hdk hd hk => Nat.le_floor
      (raw_order_sixteen_rankOne_exponent_le_effective hn hd hk hdk))
  have hcard : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have hnat : gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) ≤ 2 ^ (n + E) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp [A] at hfloor
      linarith only [hfloor, show 0 ≤ (n : ℝ) by positivity])

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_effective
