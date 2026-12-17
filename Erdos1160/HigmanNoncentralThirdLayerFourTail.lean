module

public import Erdos1160.HigmanNoncentralThirdLayerFourExhaustion
public import Erdos1160.HigmanNoncentralThirdLayerFourHighIntrinsic
public import Erdos1160.HigmanNoncentralCyclicThirdLayerTail
public import Erdos1160.HigmanNoncentralThirdLayerFourElementaryRankTwoIntrinsic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- All groups with a noncentral third layer of order four fit the effective bound. -/
theorem gWith_noncentralThirdLayerOrderFour_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralThirdLayerOrderFour (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 8) := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNoncentralThirdLayerOrderFourHighRank, HasNoncentralElementaryThirdLayerOrderFourRankTwo,
      HasNoncentralCyclicThirdLayerOrderFour]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := HasNoncentralThirdLayerOrderFour)
    (fun _ hG h => by
      rcases noncentralThirdLayerOrderFour_cover hG h with hh | he | hc
      · exact ⟨0, hh⟩
      · exact ⟨1, he⟩
      · exact ⟨2, hc⟩)
  let A := higmanExponent (n + 1) - n - 10
  have hb (i : Fin 3) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact gWith_noncentralThirdLayerOrderFourHighRank_le_effective n hn
    · exact gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_effective n hn
    · exact gWith_noncentralCyclicThirdLayerOrderFour_le_effective n hn
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 3, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => hb i
    _ = 3 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ ≤ 4 * (2 : ℝ) ^ A := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 8 = 2 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderFour_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderFour_le_effective
