module

public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianCount
public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionEffective

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Allow each normalized interior mixed rank in the abelian chart. -/
def HasFullActionAbelianNoncentralEightCharts (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ s : ℕ, s ≤ d - 2 ∧ HasFullActionAbelianNoncentralEightChart d k s G

private theorem gWith_fullActionAbelianNoncentralEightCharts_at_dims_le {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 3 = n) :
    (gWith (HasFullActionAbelianNoncentralEightCharts d k) (2 ^ ((3 + k) + d)) : ℝ) ≤
      ((n : ℝ) + 1) ^ 1 * (2 : ℝ) ^ noncentralEightChartExponent n 1 := by
  classical
  let I := {i : Fin (n + 1) // i.val ≤ d - 2}
  let N := 2 ^ ((3 + k) + d)
  let Q (i : I) := HasFullActionAbelianNoncentralEightChart d k i.val.val
  have hsum := gWith_le_sum_of_order_cover Q (n := N)
    (P := HasFullActionAbelianNoncentralEightCharts d k) (by
      rintro G _ ⟨s, hs, hchart⟩
      exact ⟨⟨⟨s, by omega⟩, hs⟩, hchart⟩)
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ noncentralEightChartExponent n 1
  let E := (k + 3) * (d * (d + 1) / 2) + 9 * k + 2 - 2 * (d - 2).choose 2
  have he : E ≤ (k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 :=
    noncentral_eight_full_action_abelian_raw_le
  have he' : (E : ℝ) ≤ ↑((k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 : ℕ) :=
    Nat.cast_le.mpr he
  have hx := raw_noncentral_eight_full_action_exponent_le_effective hn hdk
  have heB : (E : ℝ) ≤ noncentralEightChartExponent n 1 := by
    unfold noncentralEightChartExponent
    norm_num only [Nat.cast_ofNat]
    linarith only [he', hx, show (0 : ℝ) ≤ n by positivity]
  have hfixed (i : I) : (gWith (Q i) N : ℝ) ≤ B := by
    have hc := gWith_fullActionAbelianNoncentralEightChart_le (s := i.val.val) (k := k) hd
    calc
      _ ≤ (↑(2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) heB
  calc
    _ ≤ (↑(∑ i, gWith (Q i) N) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) N : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hfixed i
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) ^ 1 * B := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

/-- The normalized full-action abelian-second-layer charts fit the effective tail. -/
theorem gWith_fullActionAbelianNoncentralEightChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ s ≤ d - 2 ∧
        HasFullActionAbelianNoncentralEightChart d k s G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_noncentralEightChartCover_le_effective n 2 0 1 P HasFullActionAbelianNoncentralEightCharts
  · intro G hG hP
    obtain ⟨d, k, s, hdk, hd, hs, hchart⟩ := hcover G hG hP
    exact ⟨d, k, hdk, hd, Nat.zero_le _, s, hs, hchart⟩
  · intro d k hdk hd _
    exact gWith_fullActionAbelianNoncentralEightCharts_at_dims_le hn hd hdk

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_fullActionAbelianNoncentralEightChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_fullActionAbelianNoncentralEightChartCover_le_effective
