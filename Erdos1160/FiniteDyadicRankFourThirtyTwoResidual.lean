module

public import Erdos1160.FiniteDyadicLargeElementaryRankOneResidual
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankFourFinite

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the order-32 maximum scalar rank-four count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The order-32 maximum scalar rank-four family can be removed from any
class predicate on the finite table rows. -/
theorem gWith_le_after_excluding_rankFourThirtyTwo (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith P (2 ^ n) ≤
      gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G) (2 ^ n) +
        2 ^ (twoGroupBound n / 4 - 30) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop :=
    if b then fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G
    else HasCentralElementaryThirdLayerMaximumScalarRank 4 4
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G _ hG => by
    by_cases h : HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G
    · exact ⟨false, h⟩
    · exact ⟨true, hG, h⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith P (2 ^ n) ≤
    gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G) (2 ^ n) +
      gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 4) (2 ^ n) at hsum
  exact hsum.trans (Nat.add_le_add_left (gWith_thirtyTwoMaximumScalarRankFour_le_finite hlo hhi) _)

/-- The first-five residual after counting the order-32 rank-four family. -/
def FiniteDyadicRankFourThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicLargeElementaryRankOneResidual G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G

/-- The first-five budget includes the order-32 rank-four allowance. -/
def FiniteDyadicRankFourThirtyTwoResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicRankFourThirtyTwoResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162) + 2 ^ (u - 47) + 2 ^ (u - 81) +
      2 ^ (u - 1151) + 2 ^ (u - 30)) ≤ 2 ^ u

/-- The row-255 residual after counting the order-32 rank-four family. -/
def Table255RankFourThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  Table255LargeElementaryRankOneResidual G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G

/-- Assemble all 209 finite rows using residuals that exclude the order-32
maximum scalar rank-four family. -/
theorem twoGroupCountsBelow_256_of_rankFourThirtyTwo_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicRankFourThirtyTwoResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 →
      let u := twoGroupBound n / 4
      gWith (fun G => ((¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
          ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) ∧
          ¬ HasLargeCentralElementaryThirdLayerRankOne G) ∧
          ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G) (2 ^ n) +
        (2 ^ (u - 47) + 2 ^ (u - 81) + 2 ^ (u - 1151) + 2 ^ (u - 30)) ≤ 2 ^ u)
    (hlast : gWith Table255RankFourThirtyTwoResidual (2 ^ 255) + 2 ^ (twoGroupBound 255 / 4 - 1151) +
      2 ^ (twoGroupBound 255 / 4 - 30) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 -
        2 ^ 1204377) : TwoGroupCountsBelow 256 := by
  apply twoGroupCountsBelow_256_of_largeElementaryRankOne_residual_rows
  · intro n hlo hhi
    have hbudget := hfirst n hlo hhi
    have hsum := gWith_le_after_excluding_rankFourThirtyTwo
      FiniteDyadicLargeElementaryRankOneResidual hlo (by omega)
    change gWith FiniteDyadicLargeElementaryRankOneResidual (2 ^ n) ≤
      gWith FiniteDyadicRankFourThirtyTwoResidual (2 ^ n) +
        2 ^ (twoGroupBound n / 4 - 30) at hsum
    unfold FiniteDyadicRankFourThirtyTwoResidualBudget at hbudget
    unfold FiniteDyadicLargeElementaryRankOneResidualBudget
    omega
  · intro n hlo hhi
    have hbudget := hmiddle n hlo hhi
    have hsum := gWith_le_after_excluding_rankFourThirtyTwo
      (fun G => (¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
        ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) ∧
        ¬ HasLargeCentralElementaryThirdLayerRankOne G) (by omega : 47 ≤ n) (by omega : n ≤ 255)
    dsimp only at hbudget
    omega
  · have hsum := gWith_le_after_excluding_rankFourThirtyTwo Table255LargeElementaryRankOneResidual
      (by decide : 47 ≤ 255) (by decide : 255 ≤ 255)
    change gWith Table255LargeElementaryRankOneResidual (2 ^ 255) ≤
      gWith Table255RankFourThirtyTwoResidual (2 ^ 255) + 2 ^ (twoGroupBound 255 / 4 - 30) at hsum
    refine (Nat.add_le_add_right hsum _).trans ?_
    rw [Nat.add_right_comm]
    exact hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_rankFourThirtyTwo_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_rankFourThirtyTwo_residual_rows
