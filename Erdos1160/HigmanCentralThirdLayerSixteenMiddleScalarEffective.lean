module

public import Erdos1160.HigmanCentralThirdLayerSixteenMaximumScalar
public import Erdos1160.HigmanSixteenMiddleScalarEffective

import Erdos1160.HigmanCentralThirdLayerSixteenActionSplit
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective counts for central order-sixteen third layers with scalar ranks three through six
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The maximum scalar rank of the mixed pairing lies between three and six. -/
def HasCentralThirdLayerSixteenMiddleScalar (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 3 ≤ r ∧ r ≤ 6 ∧ HasCentralThirdLayerSixteenMaximumScalarRank r G

private abbrev supportedExponent (d k r : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * d * r - (d.choose 3 - (d - r).choose 3)

private abbrev exteriorExponent (d k r : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * r * (d + k) -
    (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2

private theorem gWith_sixteenJointChart_le_of_exponent_bounds {d k r E : ℕ}
    (hd : r ≤ d) (hk : r ≤ k) (hs : supportedExponent d k r ≤ E)
    (he : r < k → exteriorExponent d k r ≤ E) :
    gWith (HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)))
      (2 ^ ((4 + k) + d)) ≤ 2 ^ (E + 1) := by
  have hsupport := (gWith_sixteenSupportedChart_le hd hk).trans (Nat.pow_le_pow_right (by decide) hs)
  by_cases hlt : r < k
  · have h := gWith_sixteenRankBoundedChart_le hd hk
    let B := (k + 4) * (d * (d + 1) / 2) + 4 * k
    let S := d.choose 3 - (d - r).choose 3
    have hexterior : B + min (3 * r * (d + k)) (3 * d * k) - S - (d - 1).choose 2 ≤ E :=
      (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add_left (min_le_left _ _) B) S) _).trans
        (he hlt)
    refine h.trans ((Nat.add_le_add (Nat.pow_le_pow_right (by decide) hs)
      (Nat.pow_le_pow_right (by decide) hexterior)).trans_eq ?_)
    rw [pow_succ]
    omega
  · have hcover : gWith (HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)))
        (2 ^ ((4 + k) + d)) ≤ gWith (HasSixteenSupportedChart d hk) (2 ^ ((4 + k) + d)) := by
      apply gWith_le_of_order_cover
      intro G _ hG
      rcases sixteenJointChart_supported_or_exterior hk hG with hs' | he'
      · exact hs'
      · obtain ⟨c, hc, _⟩ := he'
        obtain ⟨_, _, j, hj, _⟩ := hc.2.1.2
        exact (hlt (hj.trans_lt j.isLt)).elim
    exact hcover.trans (hsupport.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The classifications by group rank and scalar rank cost two factors of
`n + 1`, and the supported/exterior split costs one bit. -/
private theorem gWith_middleScalarSixteenThirdLayer_le_of_profile_bounds (n E : ℕ)
    (hE : ∀ d k r : ℕ, d + k + 4 = n → 3 ≤ r → r ≤ 6 → r ≤ d → r ≤ k →
      supportedExponent d k r ≤ E ∧ (r < k → exteriorExponent d k r ≤ E)) :
    gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ (E + 1) := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) //
    3 ≤ i.2.val ∧ i.2.val ≤ 6 ∧ i.2.val ≤ i.1.val ∧ i.1.val + i.2.val + 4 ≤ n}
  let Q (i : I) := HasSixteenJointChart (k := n - i.val.1.val - 4) (r := i.val.2.val)
    i.val.1.val (by have := i.property.2.2.2; omega) (fun A => ∀ l, HasBinaryArrayRankAtMost i.val.2.val (A l))
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq ?_
    simp [pow_two]
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ (E + 1) := by
    let d := i.val.1.val
    let k := n - d - 4
    let r := i.val.2.val
    have hr : 3 ≤ r := i.property.1
    have hr' : r ≤ 6 := i.property.2.1
    have hrd : r ≤ d := i.property.2.2.1
    have hrk : r ≤ k := by have := i.property.2.2.2; dsimp [d, k, r]; omega
    have hdk : d + k + 4 = n := by have := i.property.2.2.2; dsimp [d, k]; omega
    obtain ⟨hs, he⟩ := hE d k r hdk hr hr' hrd hrk
    have h := gWith_sixteenJointChart_le_of_exponent_bounds hrd hrk hs he
    rw [show (4 + k) + d = n by omega] at h
    exact h
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨r, hr, hr', hrank⟩ := h
      obtain ⟨d, k, hdk, _, hrd, hrk, hchart⟩ := sixteenMaximumScalarRank_joint_chart_cover hG hrank
      let i : I := ⟨(⟨d, by omega⟩, ⟨r, by omega⟩), hr, hr', hrd, by
        change d + r + 4 ≤ n
        omega⟩
      have he : k = n - d - 4 := by omega
      subst k
      exact ⟨i, by simpa only [Q, i] using hchart⟩
    _ ≤ ∑ _i : I, 2 ^ (E + 1) := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ (E + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- The middle scalar ranks use at most one part in `2^15` of the effective allowance. -/
theorem gWith_middleScalarSixteenThirdLayer_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 15) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 16)
  let E := ⌊A⌋₊
  have hraw (d k r : ℕ) (hdk : d + k + 4 = n) (hr : 3 ≤ r) (hr' : r ≤ 6)
      (hd : r ≤ d) (hk : r ≤ k) :
      (supportedExponent d k r : ℝ) ≤ A ∧ (exteriorExponent d k r : ℝ) ≤ A := by
    have hcharge : 3 * r * (d + k) ≤ 18 * (d + k) := Nat.mul_le_mul_right _ (by omega)
    have hs : 3 * d * r ≤ 18 * (d + k) := by
      rw [show 3 * d * r = (3 * r) * d by ac_rfl]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right d k)).trans hcharge
    have hS := sixteenMiddleScalarExponent_le_effective hn hr hd hk hdk hs
    have hE := sixteenMiddleScalarExponent_le_effective hn hr hd hk hdk hcharge
    change (supportedExponent d k r : ℝ) + (2 * (n : ℝ) + 16) ≤ _ at hS
    have hdrop : exteriorExponent d k r ≤
        (k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * r * (d + k) - (d.choose 3 - (d - r).choose 3) :=
      Nat.sub_le _ _
    constructor
    · dsimp only [A]
      linarith only [hS]
    · apply (Nat.cast_le.mpr hdrop).trans
      dsimp only [A]
      linarith only [hE]
  have hA : 0 ≤ A := (by positivity : (0 : ℝ) ≤ supportedExponent 3 (n - 7) 3).trans
    (hraw 3 (n - 7) 3 (by omega) (by decide) (by decide) (by decide) (by omega)).1
  have hcount := gWith_middleScalarSixteenThirdLayer_le_of_profile_bounds n E (by
    intro d k r hdk hr hr' hd hk
    obtain ⟨hs, he⟩ := hraw d k r hdk hr hr' hd hk
    exact ⟨Nat.le_floor hs, fun _ => Nat.le_floor he⟩)
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) 2
  have hnat : gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) ≤ 2 ^ (2 * n + (E + 1)) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + (E + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + (E + 1) : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp only [A] at hfloor
      linarith only [hfloor])

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_middleScalarSixteenThirdLayer_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_middleScalarSixteenThirdLayer_le_effective
