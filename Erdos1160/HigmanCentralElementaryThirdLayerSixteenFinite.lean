module

public import Erdos1160.HigmanCentralElementaryThirdLayerSixteenTail
public import Erdos1160.HigmanCentralThirdLayerSixteenFinite
public import Erdos1160.HigmanCentralThirdLayerSixteenMiddleScalarBounds
public import Erdos1160.HigmanCentralThirdLayerSixteenRankOneBounds
public import Erdos1160.HigmanCentralThirdLayerSixteenRankTwoFinite

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite bounds for a central elementary third layer of order sixteen
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The four scalar-rank families cover the complete central elementary
order-sixteen predicate on every finite row. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_sum {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    let u := twoGroupBound n / 4
    gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen (2 ^ n) ≤
      2 ^ (u - 49) + 2 ^ (u - 146) + 2 ^ (u - 85) + 2 ^ (u - 49) := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop := ![HasCentralThirdLayerSixteenRankOne,
    HasCentralThirdLayerSixteenMaximumScalarRank 2, HasCentralThirdLayerSixteenMiddleScalar,
    HasCentralThirdLayerSixteenHighScalar]
  have hsum := gWith_le_sum_of_order_cover Q
    (n := 2 ^ n) (P := HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen)
    (fun G _ h => by
      rcases centralElementaryThirdLayerOrderSixteen_cover h with h₁ | h₂ | h₃ | h₄
      · exact ⟨0, h₁⟩
      · exact ⟨1, h₂⟩
      · exact ⟨2, h₃⟩
      · exact ⟨3, h₄⟩)
  rw [Fin.sum_univ_four] at hsum
  change gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen (2 ^ n) ≤
    gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) +
    gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) +
    gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) +
    gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) at hsum
  have h₁ := gWith_centralThirdLayerSixteenRankOne_le_finite hlo hhi
  have h₂ := gWith_sixteenMaximumScalarRankTwo_le_finite hlo hhi
  have h₃ := gWith_middleScalarSixteenThirdLayer_le_finite hlo hhi
  have h₄ := gWith_highScalarSixteenThirdLayer_le_finite hlo hhi
  dsimp only
  omega

/-- The complete central elementary order-sixteen predicate fits every
finite quarter-bit row with 47 bits of reserve. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 47) := by
  let u := twoGroupBound n / 4
  have hu : 49 ≤ u := by
    have h := sixteenRankTwoSupportedTwoColumnsExponent_le_finite hlo hhi (d := n - 6) (by omega)
    dsimp only [u]
    omega
  have h₂ : 2 ^ (u - 146) ≤ (2 : ℕ) ^ (u - 49) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2 ^ (u - 85) ≤ (2 : ℕ) ^ (u - 49) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ (u - 49) + 2 ^ (u - 146) + 2 ^ (u - 85) + 2 ^ (u - 49) :=
      gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_sum hlo hhi
    _ ≤ 2 ^ (u - 49) * 4 := by omega
    _ = 2 ^ (u - 47) := by
      rw [show u - 47 = u - 49 + 2 by omega, pow_add]
      rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_finite
