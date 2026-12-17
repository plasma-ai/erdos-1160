module

public import Erdos1160.HigmanCyclicThirdLayerLowRankChartEffective

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The cyclic order-four group charts with enough Jacobi and square-parity
constraints for the effective bound. -/
def HasCyclicOrderFourCountedChart (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ d k : ℕ, d + k + 2 = n ∧
    ((3 ≤ d ∧ 3 ≤ k ∧ HasLargeRankCyclicThirdLayerChart d k G) ∨
      (2 ≤ d ∧ 2 ≤ k ∧ HasLowRankCyclicThirdLayerChart d k G))

/-- The normalized large- and low-rank charts together count their
entire family of cyclic order-four groups. -/
theorem gWith_cyclicOrderFourCountedChart_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (HasCyclicOrderFourCountedChart n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 9) := by
  let P (G : FiniteGrp.{0}) := ∃ d k : ℕ, d + k + 2 = n ∧ 3 ≤ d ∧ 3 ≤ k ∧ HasLargeRankCyclicThirdLayerChart d k G
  let R (G : FiniteGrp.{0}) := ∃ d k : ℕ, d + k + 2 = n ∧ 2 ≤ d ∧ 2 ≤ k ∧ HasLowRankCyclicThirdLayerChart d k G
  let Q : Fin 2 → FiniteGrp.{0} → Prop := ![P, R]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := HasCyclicOrderFourCountedChart n) (fun _ _ h => by
    obtain ⟨d, k, hdk, h | h⟩ := h
    · exact ⟨0, d, k, hdk, h⟩
    · exact ⟨1, d, k, hdk, h⟩)
  let A := higmanExponent (n + 1) - n - 10
  have hP := gWith_largeRankCyclicThirdLayerChartCover_le_effective n hn P (fun _ _ h => h)
  have hR := gWith_lowRankCyclicThirdLayerChartCover_le_effective n hn R (fun _ _ h => h)
  have h (i : Fin 2) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact hP
    · exact hR
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 2, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => h i
    _ = 2 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 9 = 1 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_cyclicOrderFourCountedChart_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_cyclicOrderFourCountedChart_le_effective
