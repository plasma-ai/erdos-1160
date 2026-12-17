module

public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankTwoExteriorFinite
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoSupportedFiniteCount
import all Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Finite bounds for a central order-32 third layer of maximum scalar rank two -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The supported and exterior charts count the maximum-rank-two family on every finite row. -/
theorem gWith_thirtyTwoMaximumScalarRankTwo_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 2) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 63) := by
  let u := twoGroupBound n / 4
  let P : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasCentralThirdLayerThirtyTwoRankTwoSupported, HasCentralThirdLayerThirtyTwoRankTwoExterior]
  have hsum := gWith_le_sum_of_order_cover P (n := 2 ^ n)
    (P := HasCentralElementaryThirdLayerMaximumScalarRank 4 2) (fun G _ h => by
      obtain ⟨hcent, e, c, hc, hr, hcap⟩ := maximumScalar_first_coordinate h
      by_cases hker : (c.compr₂ (LinearMap.proj 0)).ker ≤ c.ker
      · exact ⟨0, hcent, e, c, hc, hr, hker⟩
      · exact ⟨1, hcent, e, c, hc, hr, hcap, hker⟩)
  rw [Fin.sum_univ_two] at hsum
  change _ ≤ gWith HasCentralThirdLayerThirtyTwoRankTwoSupported (2 ^ n) +
    gWith HasCentralThirdLayerThirtyTwoRankTwoExterior (2 ^ n) at hsum
  have hu : 64 ≤ u := by
    have h := thirtyTwoRankTwoSupportedTwoColumnsExponent_le_finite (d := n - 7) hlo hhi (by omega)
    dsimp only [u]
    omega
  have hp := gWith_centralThirdLayerThirtyTwoRankTwoSupported_le_finite hlo hhi
  have hq := gWith_centralThirdLayerThirtyTwoRankTwoExterior_le_finite hlo hhi
  have hp' : gWith HasCentralThirdLayerThirtyTwoRankTwoSupported (2 ^ n) ≤ 2 ^ (u - 64) :=
    hp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 ^ (u - 64) + 2 ^ (u - 64) := hsum.trans (Nat.add_le_add hp' hq)
    _ = 2 ^ (u - 63) := by rw [← two_mul, ← pow_succ']; congr 1; omega

/-- Remove this counted family from a finite table predicate at its exact allowance. -/
theorem gWith_le_after_excluding_rankTwoThirtyTwo (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith P (2 ^ n) ≤
      gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G) (2 ^ n) +
        2 ^ (twoGroupBound n / 4 - 63) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop :=
    if b then fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G
    else HasCentralElementaryThirdLayerMaximumScalarRank 4 2
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G _ hG => by
    by_cases h : HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G
    · exact ⟨false, h⟩
    · exact ⟨true, hG, h⟩)
  rw [Fintype.sum_bool] at hsum
  change _ ≤ gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G) (2 ^ n) +
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 2) (2 ^ n) at hsum
  exact hsum.trans (Nat.add_le_add_left (gWith_thirtyTwoMaximumScalarRankTwo_le_finite hlo hhi) _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankTwo_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankTwo_le_finite
