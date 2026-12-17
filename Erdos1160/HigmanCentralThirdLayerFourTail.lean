module

public import Erdos1160.HigmanCentralThirdLayerFourProfiles
public import Erdos1160.HigmanCentralCyclicThirdLayerFourTail

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The whole order-four third-layer contribution fits the effective
bound when the third layer is central and the second is noncentral. -/
theorem gWith_noncentralSecondLayerAndCentralThirdLayerOrderFour_le_effective
    (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndCentralThirdLayerOrderFour (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 7) := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour,
      HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasNoncentralSecondLayerAndCentralThirdLayerOrderFour) (fun _ _ h => by
      rcases centralThirdLayerOrderFour_cover h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  let A := higmanExponent (n + 1) - n - 8
  have hb (i : Fin 2) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderFour_le_effective n hn
    · exact (gWith_noncentralSecondLayerAndCentralCyclicThirdLayerOrderFour_le_effective n hn).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [A]; linarith))
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 2, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => hb i
    _ = 2 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 7 = 1 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralThirdLayerOrderFour_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralThirdLayerOrderFour_le_effective
