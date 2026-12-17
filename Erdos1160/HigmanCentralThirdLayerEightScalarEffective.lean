module

public import Erdos1160.HigmanCentralThirdLayerEightIntrinsic
public import Erdos1160.HigmanJacobiOrderEightArithmetic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The exponent before summing over the two chart indices. -/
noncomputable def orderEightChartExponent (n : ℕ) : ℝ :=
  higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)

/-- Sum fixed-dimension chart counts at the scale of the effective bound. -/
theorem gWith_orderEightChartCover_le_effective
    (n m : ℕ) (P : FiniteGrp.{0} → Prop) (Q : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 3 = n ∧ m ≤ d ∧ m ≤ k ∧ Q d k G)
    (hcount : ∀ d k : ℕ, d + k + 3 = n → m ≤ d → m ≤ k →
      (gWith (Q d k) (2 ^ ((3 + k) + d)) : ℝ) ≤
        ((n : ℝ) + 1) * (2 : ℝ) ^ orderEightChartExponent n) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // m ≤ d.val ∧ d.val + m + 3 ≤ n}
  let C (i : I) := Q i.val.val (n - i.val.val - 3)
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    have hdm : d + m + 3 ≤ n := by omega
    let i : I := ⟨⟨d, by omega⟩, hd, hdm⟩
    refine ⟨i, ?_⟩
    change Q d (n - d - 3) G
    rwa [show n - d - 3 = k by omega])
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ orderEightChartExponent n
  have hfixed (i : I) : (gWith (C i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) * B := by
    let d := i.val.val
    let k := n - d - 3
    have hdm : d + m + 3 ≤ n := i.property.2
    have hk : m ≤ k := by dsimp [k]; omega
    have hdk : d + k + 3 = n := by dsimp [k]; omega
    have horder : (3 + k) + d = n := by omega
    have h := hcount d k hdk i.property.1 hk
    rw [horder] at h
    exact h
  calc
    _ ≤ (↑(∑ i, gWith (C i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (C i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) * B := Finset.sum_le_sum fun i _ => hfixed i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ 2) * B := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ ≤ (2 : ℝ) ^ (n * 2 : ℕ) * B := by
      rw [pow_mul]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [B, orderEightChartExponent]
      push_cast
      ring

/-- The intrinsic order-eight family with a large scalar action
fits the effective bound. -/
theorem gWith_centralThirdLayerEightHighScalar_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerEightHighScalar (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_orderEightChartCover_le_effective n 4 _ HasHighRankThreeScalarChart
    (fun _ hG hP => highScalarEightThirdLayer_chart_cover hG hP)
  intro d k hdk hd hk
  have hx := raw_order_eight_high_exponent_le_effective (r := 4) hn le_rfl hd hk hdk
  have hc := gWith_highRankThreeScalarChart_le d k
  let E := (k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
    (d.choose 3 - (d - 4).choose 3)
  have hEA : (E : ℝ) ≤ orderEightChartExponent n := by
    dsimp [E, orderEightChartExponent]
    linarith only [hx]
  calc
    _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ _ := by
      have hdn : d ≤ n := by omega
      exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hdn)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)

/-- The intrinsic order-eight family with maximum scalar action rank
two or three fits the effective bound. -/
theorem gWith_centralThirdLayerEightMediumScalar_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerEightMediumScalar (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_orderEightChartCover_le_effective n 2 _ HasMediumRankThreeScalarChart
    (fun _ hG hP => mediumScalarEightThirdLayer_chart_cover hG hP)
  intro d k hdk hd hk
  have hx := raw_order_eight_low_exponent_le_effective (a := 6 * (d + k)) hn hd hdk le_rfl
  have hc := gWith_mediumRankThreeScalarChart_le d k
  let E := (k + 3) * (d * (d + 1) / 2) + 3 * k + 6 * (d + k) - (d - 2) ^ 2
  have hEA : (E : ℝ) ≤ orderEightChartExponent n := by
    dsimp [E, orderEightChartExponent]
    linarith only [hx]
  calc
    _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ _ := by
      have hdn : d ≤ n := by omega
      exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hdn)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightHighScalar_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightHighScalar_le_effective

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalar_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightMediumScalar_le_effective
