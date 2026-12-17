module

public import Erdos1160.FiniteDyadicCyclicAndElementaryEightResidual
public import Erdos1160.FiniteNoncentralCyclicThirdLayerFour

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the noncentral cyclic third-layer count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The remaining groups after also counting cyclic noncentral third layers of order four. -/
def FiniteDyadicNoncentralCyclicFourResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicCyclicAndElementaryEightResidual G ∧ ¬ HasNoncentralCyclicThirdLayerOrderFour G

/-- The residual count and the established families fit the finite row allowance. -/
def FiniteDyadicNoncentralCyclicFourResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicNoncentralCyclicFourResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6)) ≤ 2 ^ u

/-- The original row follows from the narrowed residual count. -/
theorem twoGroupCount_of_finiteDyadicNoncentralCyclicFourResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicNoncentralCyclicFourResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicCyclicAndElementaryEightResidualBudget hn hn'
  let C (b : Bool) := if b then HasNoncentralCyclicThirdLayerOrderFour else FiniteDyadicNoncentralCyclicFourResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := FiniteDyadicCyclicAndElementaryEightResidual)
    (fun G _ h => by
      by_cases hC : HasNoncentralCyclicThirdLayerOrderFour G
      · exact ⟨true, hC⟩
      · exact ⟨false, h, hC⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith FiniteDyadicCyclicAndElementaryEightResidual (2 ^ n) ≤
    gWith HasNoncentralCyclicThirdLayerOrderFour (2 ^ n) + gWith FiniteDyadicNoncentralCyclicFourResidual (2 ^ n) at hsum
  have hC := gWith_noncentralCyclicThirdLayerOrderFour_le_finite n hn hn'
  unfold FiniteDyadicNoncentralCyclicFourResidualBudget at hbudget
  unfold FiniteDyadicCyclicAndElementaryEightResidualBudget
  omega

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicNoncentralCyclicFourResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicNoncentralCyclicFourResidualBudget
