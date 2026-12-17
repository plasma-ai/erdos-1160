module

public import Erdos1160.HigmanRankOneIntrinsicCount
public import Erdos1160.HigmanJacobiRawEffective

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The noncentral second-layer branch with third layer of order two. -/
def HasNoncentralSecondLayerAndThirdLayerOrderTwo (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  Nat.card (exponentTwoLayer R) = 2 ∧ ¬ R ≤ Subgroup.center G

/-- Adding the two pairing-rank regimes uses one of the ten bits of allowance. -/
theorem gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_of_rank_bounds (n : ℕ)
    (hlarge : (gWith HasLargeThirdLayerPairing (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10))
    (hone : (gWith HasRankOneThirdLayerPairing (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10)) :
    (gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 9) := by
  let Q (b : Bool) (G : FiniteGrp.{0}) : Prop :=
    if b then HasLargeThirdLayerPairing G else HasRankOneThirdLayerPairing G
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n →
      HasNoncentralSecondLayerAndThirdLayerOrderTwo G → ∃ b, Q b G := by
    intro G _ hG
    rcases thirdLayerPairing_large_or_rankOne hG.1 hG.2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hsum : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) ≤
      gWith HasLargeThirdLayerPairing (2 ^ n) + gWith HasRankOneThirdLayerPairing (2 ^ n) := by
    have h := gWith_le_sum_of_order_cover Q hcover
    rw [Fintype.sum_bool] at h
    exact h
  let A := higmanExponent (n + 1) - (n : ℝ) - 10
  calc
    _ ≤ (gWith HasLargeThirdLayerPairing (2 ^ n) : ℝ) + gWith HasRankOneThirdLayerPairing (2 ^ n) := by
      exact_mod_cast hsum
    _ ≤ (2 : ℝ) ^ A + (2 : ℝ) ^ A := add_le_add hlarge hone
    _ = (2 : ℝ) ^ A * 2 := by ring
    _ = (2 : ℝ) ^ (A + 1) := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ = _ := by
      congr 1
      dsimp [A]
      ring

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_of_rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_of_rank_bounds
