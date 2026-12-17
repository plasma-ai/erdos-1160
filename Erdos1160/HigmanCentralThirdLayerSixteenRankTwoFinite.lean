module

public import Erdos1160.HigmanCentralThirdLayerSixteenExteriorBounds
public import Erdos1160.HigmanCentralThirdLayerSixteenMaximumScalar
public import Erdos1160.HigmanCentralThirdLayerSixteenSupportedFiniteCount

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite bounds at maximum scalar rank two for a central third layer of order sixteen
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The supported and exterior charts cover all actual groups of maximum
scalar rank two, with 146 bits of reserve on each finite row. -/
theorem gWith_sixteenMaximumScalarRankTwo_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 146) := by
  let P (G : FiniteGrp.{0}) :=
    ∃ d k : ℕ, d + k + 4 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G
  let Q : Fin 2 → FiniteGrp.{0} → Prop := ![HasCentralThirdLayerSixteenRankTwoSupported, P]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := HasCentralThirdLayerSixteenMaximumScalarRank 2)
    (fun G hG h => by
      rcases sixteenMaximumScalarRankTwo_supported_or_exterior_chart hG h with hs | he
      · exact ⟨0, hs⟩
      · exact ⟨1, he⟩)
  rw [Fin.sum_univ_two] at hsum
  change gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) ≤
    gWith HasCentralThirdLayerSixteenRankTwoSupported (2 ^ n) + gWith P (2 ^ n) at hsum
  let u := twoGroupBound n / 4
  have hu : 147 ≤ u := by
    have h := sixteenRankTwoSupportedTwoColumnsExponent_le_finite hlo hhi (d := n - 6) (by omega)
    dsimp only [u]
    omega
  have hS := gWith_centralThirdLayerSixteenRankTwoSupported_le_finite hlo hhi
  have hE := gWith_sixteenRankTwoExterior_le_finite hlo hhi P (fun _ _ h => h)
  have hSE : 2 ^ (u - 188) ≤ (2 : ℕ) ^ (u - 147) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ gWith HasCentralThirdLayerSixteenRankTwoSupported (2 ^ n) + gWith P (2 ^ n) := hsum
    _ ≤ 2 ^ (u - 147) + 2 ^ (u - 147) := Nat.add_le_add (hS.trans hSE) hE
    _ = 2 ^ (u - 146) := by rw [show u - 146 = u - 147 + 1 by omega, pow_succ, Nat.mul_two]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenMaximumScalarRankTwo_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenMaximumScalarRankTwo_le_finite
