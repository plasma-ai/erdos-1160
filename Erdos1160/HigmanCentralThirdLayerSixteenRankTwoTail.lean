module

public import Erdos1160.HigmanCentralThirdLayerSixteenMaximumScalar
public import Erdos1160.Hypotheses

import all Erdos1160.HigmanCentralThirdLayerSixteenActionCount
import Erdos1160.HigmanSixteenRankTwoEffective
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The effective count for the central elementary order-sixteen rank-two family
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private abbrev sixteenRankTwoCountExponent (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) - (d - 2) ^ 2

private theorem gWith_sixteenRankTwoJointChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost 2 (A l)))
      (2 ^ ((4 + k) + d)) ≤ 2 ^ sixteenRankTwoCountExponent d k := by
  have hA := card_threeActions_le
    (fun (A : Fin 3 → Fin d → Fin k → ZMod 2) => ∀ l, HasBinaryArrayRankAtMost 2 (A l))
    (HasBinaryArrayRankAtMost 2) (fun _ h => h) (card_binaryRankBoundedArray_le 2 d k)
  rw [← Nat.mul_assoc] at hA
  have h := gWith_sixteenJointChart_le (s := 0) hd hk _ hA (fun _ _ => ⟨0, Nat.zero_le _⟩)
  exact h.trans (Nat.pow_le_pow_right (by decide) (by
    simp only [Nat.sub_zero]
    exact Nat.sub_le_sub_left (sq_sub_two_le_jacobi_saving le_rfl hd) _))

private theorem gWith_sixteenMaximumScalarRankTwo_le_of_profile_bound (n E : ℕ)
    (hE : ∀ d k : ℕ, d + k + 4 = n → 2 ≤ d → 2 ≤ k → sixteenRankTwoCountExponent d k ≤ E) :
    gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) ≤ (n + 1) * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) // 2 ≤ i.val ∧ i.val + 6 ≤ n}
  let Q (i : I) := HasSixteenJointChart (k := n - i.val.val - 4) (r := 2) i.val.val
    (by have := i.property.2; omega) (fun A => ∀ l, HasBinaryArrayRankAtMost 2 (A l))
  have hI : Fintype.card I ≤ n + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective).trans_eq
      (Fintype.card_fin (n + 1))
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 4
    have hd : 2 ≤ d := i.property.1
    have hdk : d + k + 4 = n := by have := i.property.2; dsimp [d, k]; omega
    have hk : 2 ≤ k := by have := i.property.2; dsimp [d, k]; omega
    have horder : (4 + k) + d = n := by omega
    have h := gWith_sixteenRankTwoJointChart_le hd hk
    rw [horder] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (hE d k hdk hd hk))
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, hdk, _, hd, hk, hChart⟩ := sixteenMaximumScalarRank_joint_chart_cover hG h
      let i : I := ⟨⟨d, by omega⟩, hd, by change d + 6 ≤ n; omega⟩
      have h' : k = n - d - 4 := by omega
      subst k
      exact ⟨i, hChart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- Every maximum scalar rank-two group fits the effective allowance. -/
theorem gWith_sixteenMaximumScalarRankTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 16) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 16)
  let E := ⌊A⌋₊
  have hraw (d k : ℕ) (hdk : d + k + 4 = n) (hd : 2 ≤ d) :
      (sixteenRankTwoCountExponent d k : ℝ) ≤ A := by
    have h := sixteenRankTwoExponent_le_effective (a := 6 * (d + k)) hn hd hdk le_rfl
    change (sixteenRankTwoCountExponent d k : ℝ) + _ ≤ _ at h
    dsimp only [A]
    linarith
  have hA : 0 ≤ A := (by positivity : (0 : ℝ) ≤ sixteenRankTwoCountExponent 2 (n - 6)).trans
    (hraw 2 (n - 6) (by omega) le_rfl)
  have hcount := gWith_sixteenMaximumScalarRankTwo_le_of_profile_bound n E
    (fun d k hdk hd _ => Nat.le_floor (hraw d k hdk hd))
  have hcard : n + 1 ≤ 2 ^ (2 * n) := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hnat : gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) ≤ 2 ^ (2 * n + E) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp only [A] at hfloor
      linarith)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenMaximumScalarRankTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenMaximumScalarRankTwo_le_effective
