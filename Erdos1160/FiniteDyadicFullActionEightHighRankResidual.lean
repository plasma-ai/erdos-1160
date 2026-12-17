module

public import Erdos1160.FiniteDyadicNoncentralFourResidual
public import Erdos1160.FiniteNoncentralEightFullActionHighRank

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the high-rank order-eight full-action count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The residual after counting the full-action order-eight groups with lower form rank at least four. -/
def FiniteDyadicFullActionEightHighRankResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicNoncentralFourResidual G ∧ ¬ HasNoncentralThirdLayerOrderEightFullActionHighRank G

/-- The residual and the established class counts fit the finite row allowance. -/
def FiniteDyadicFullActionEightHighRankResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicFullActionEightHighRankResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) + 2 ^ (u - 468) + 2 ^ (u - 418)) ≤ 2 ^ u

/-- The original rows follow from the narrowed count of residual groups. -/
theorem twoGroupCount_of_finiteDyadicFullActionEightHighRankResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicFullActionEightHighRankResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicNoncentralFourResidualBudget hn hn'
  let C (b : Bool) := if b then HasNoncentralThirdLayerOrderEightFullActionHighRank
    else FiniteDyadicFullActionEightHighRankResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := FiniteDyadicNoncentralFourResidual)
    (fun G _ h => by
      by_cases hC : HasNoncentralThirdLayerOrderEightFullActionHighRank G
      · exact ⟨true, hC⟩
      · exact ⟨false, h, hC⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith FiniteDyadicNoncentralFourResidual (2 ^ n) ≤
    gWith HasNoncentralThirdLayerOrderEightFullActionHighRank (2 ^ n) +
      gWith FiniteDyadicFullActionEightHighRankResidual (2 ^ n) at hsum
  have hC := gWith_noncentralThirdLayerOrderEightFullActionHighRank_le_finite n hn hn'
  unfold FiniteDyadicFullActionEightHighRankResidualBudget at hbudget
  unfold FiniteDyadicNoncentralFourResidualBudget
  omega

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicFullActionEightHighRankResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicFullActionEightHighRankResidualBudget
