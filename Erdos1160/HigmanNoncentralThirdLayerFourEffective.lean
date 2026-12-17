module

public import Erdos1160.HigmanNoncentralThirdLayerFourHighCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Reserve the chart indices before summing the fixed-dimension counts. -/
noncomputable def noncentralFourChartExponent (n j : ℕ) : ℝ :=
  higmanExponent (n + 1) - (n : ℝ) - (((j : ℝ) + 1) * (n : ℝ) + 10)

/-- Sum fixed-dimension counts for a noncentral order-four third layer. -/
theorem gWith_noncentralFourChartCover_le_effective
    (n m j : ℕ) (P : FiniteGrp.{0} → Prop) (Q : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 2 = n ∧ m ≤ d ∧ m ≤ k ∧ Q d k G)
    (hcount : ∀ d k : ℕ, d + k + 2 = n → m ≤ d → m ≤ k →
      (gWith (Q d k) (2 ^ ((2 + k) + d)) : ℝ) ≤
        ((n : ℝ) + 1) ^ j * (2 : ℝ) ^ noncentralFourChartExponent n j) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // m ≤ d.val ∧ d.val + m + 2 ≤ n}
  let C (i : I) := Q i.val.val (n - i.val.val - 2)
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    have hdm : d + m + 2 ≤ n := by omega
    let i : I := ⟨⟨d, by omega⟩, hd, hdm⟩
    refine ⟨i, ?_⟩
    change Q d (n - d - 2) G
    rwa [show n - d - 2 = k by omega])
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ noncentralFourChartExponent n j
  have hfixed (i : I) : (gWith (C i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) ^ j * B := by
    let d := i.val.val
    let k := n - d - 2
    have hdm : d + m + 2 ≤ n := i.property.2
    have hk : m ≤ k := by dsimp [k]; omega
    have hdk : d + k + 2 = n := by dsimp [k]; omega
    have horder : (2 + k) + d = n := by omega
    have h := hcount d k hdk i.property.1 hk
    rw [horder] at h
    exact h
  calc
    _ ≤ (↑(∑ i, gWith (C i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (C i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) ^ j * B := Finset.sum_le_sum fun i _ => hfixed i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) ^ j * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ (j + 1)) * B := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ ≤ (2 : ℝ) ^ (n * (j + 1) : ℕ) * B := by
      rw [pow_mul]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [B, noncentralFourChartExponent]
      push_cast
      ring

/-- A family covered by large-rank quotient-scalar charts obeys the effective
count at the tail scale. -/
theorem gWith_highRankNoncentralFourChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 2 = n ∧ 3 ≤ d ∧ 3 ≤ k ∧ HasHighRankNoncentralFourChart d k G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_noncentralFourChartCover_le_effective n 3 1 P HasHighRankNoncentralFourChart hcover
  intro d k hdk hd hk
  have hx := raw_noncentral_four_high_exponent_le_effective (r := 3) hn le_rfl hd hk hdk
  have hc := gWith_highRankNoncentralFourChart_le d k
  let E := (k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 -
    (d.choose 3 - (d - 3).choose 3)
  have hEA : (E : ℝ) ≤ noncentralFourChartExponent n 1 := by
    dsimp [E, noncentralFourChartExponent]
    push_cast
    linarith only [hx]
  calc
    _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ _ := by
      rw [pow_one]
      have hdn : d ≤ n := by omega
      exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hdn)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralFourChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralFourChartCover_le_effective

/-- info: 'Erdos1160.Higman.gWith_highRankNoncentralFourChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highRankNoncentralFourChartCover_le_effective
