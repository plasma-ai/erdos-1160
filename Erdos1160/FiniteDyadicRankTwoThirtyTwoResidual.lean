module

public import Erdos1160.FiniteDyadicRankThreeThirtyTwoResidual
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankTwoFinite

/-! # Finite dyadic rows after the order-32 maximum scalar rank-two count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The first-five residual after counting the order-32 rank-two family. -/
def FiniteDyadicRankTwoThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicRankThreeThirtyTwoResidual G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G

/-- The first-five budget includes the order-32 rank-two allowance. -/
def FiniteDyadicRankTwoThirtyTwoResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicRankTwoThirtyTwoResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162) + 2 ^ (u - 47) + 2 ^ (u - 81) +
      2 ^ (u - 1151) + 2 ^ (u - 30) + 2 ^ (u - 64) + 2 ^ (u - 63)) ≤ 2 ^ u

/-- Charge the rank-two family once in the previous first-five budget. -/
theorem finiteDyadicRankThreeThirtyTwoResidualBudget_of_rankTwoThirtyTwo {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (h : FiniteDyadicRankTwoThirtyTwoResidualBudget n) :
    FiniteDyadicRankThreeThirtyTwoResidualBudget n := by
  have hsum := gWith_le_after_excluding_rankTwoThirtyTwo FiniteDyadicRankThreeThirtyTwoResidual hlo hhi
  change gWith FiniteDyadicRankThreeThirtyTwoResidual (2 ^ n) ≤
    gWith FiniteDyadicRankTwoThirtyTwoResidual (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 63) at hsum
  unfold FiniteDyadicRankTwoThirtyTwoResidualBudget at h
  unfold FiniteDyadicRankThreeThirtyTwoResidualBudget
  omega

/-- The row-255 residual after counting the order-32 rank-two family. -/
def Table255RankTwoThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  Table255RankThreeThirtyTwoResidual G ∧ ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G

/-- Assemble all 209 rows after removing the order-32 maximum scalar rank-two family. -/
theorem twoGroupCountsBelow_256_of_rankTwoThirtyTwo_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicRankTwoThirtyTwoResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 →
      let u := twoGroupBound n / 4
      gWith (fun G => ((((¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
          ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) ∧
          ¬ HasLargeCentralElementaryThirdLayerRankOne G) ∧
          ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G) ∧
          ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 3 G) ∧
          ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 2 G) (2 ^ n) +
        (2 ^ (u - 47) + 2 ^ (u - 81) + 2 ^ (u - 1151) + 2 ^ (u - 30) + 2 ^ (u - 64) +
          2 ^ (u - 63)) ≤ 2 ^ u)
    (hlast : gWith Table255RankTwoThirtyTwoResidual (2 ^ 255) + 2 ^ (twoGroupBound 255 / 4 - 1151) +
      2 ^ (twoGroupBound 255 / 4 - 30) + 2 ^ (twoGroupBound 255 / 4 - 64) +
      2 ^ (twoGroupBound 255 / 4 - 63) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 -
        2 ^ 1204377) : TwoGroupCountsBelow 256 := by
  apply twoGroupCountsBelow_256_of_rankThreeThirtyTwo_residual_rows
  · intro n hlo hhi
    exact finiteDyadicRankThreeThirtyTwoResidualBudget_of_rankTwoThirtyTwo hlo (by omega) (hfirst n hlo hhi)
  · intro n hlo hhi
    have hbudget := hmiddle n hlo hhi
    have hsum := gWith_le_after_excluding_rankTwoThirtyTwo
      (fun G => (((¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
        ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) ∧
        ¬ HasLargeCentralElementaryThirdLayerRankOne G) ∧
        ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 4 G) ∧
        ¬ HasCentralElementaryThirdLayerMaximumScalarRank 4 3 G)
      (by omega : 47 ≤ n) (by omega : n ≤ 255)
    dsimp only at hbudget
    omega
  · have hsum := gWith_le_after_excluding_rankTwoThirtyTwo Table255RankThreeThirtyTwoResidual
      (by decide : 47 ≤ 255) (by decide : 255 ≤ 255)
    let N := gWith Table255RankTwoThirtyTwoResidual (2 ^ 255)
    let a : ℕ := 2 ^ (twoGroupBound 255 / 4 - 1151)
    let b : ℕ := 2 ^ (twoGroupBound 255 / 4 - 30)
    let c : ℕ := 2 ^ (twoGroupBound 255 / 4 - 64)
    let d : ℕ := 2 ^ (twoGroupBound 255 / 4 - 63)
    change gWith Table255RankThreeThirtyTwoResidual (2 ^ 255) ≤ N + d at hsum
    change N + a + b + c + d ≤ _ at hlast
    calc
      _ ≤ N + d + a + b + c := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hsum a) b) c
      _ = N + a + d + b + c := congrArg (fun e : ℕ => e + b + c) (Nat.add_right_comm N d a)
      _ = N + a + b + d + c := congrArg (· + c) (Nat.add_right_comm (N + a) d b)
      _ = N + a + b + c + d := Nat.add_right_comm (N + a + b) d c
      _ ≤ _ := hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_rankTwoThirtyTwo_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_rankTwoThirtyTwo_residual_rows
