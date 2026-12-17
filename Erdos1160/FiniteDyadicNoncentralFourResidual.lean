module

public import Erdos1160.FiniteDyadicNoncentralFourLowRankResidual
public import Erdos1160.FiniteNoncentralElementaryHighThirdLayerFour

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after all noncentral third layers of order four
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The remaining groups after counting every noncentral third layer of order four. -/
def FiniteDyadicNoncentralFourResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicNoncentralFourLowRankResidual G ∧ ¬ HasNoncentralThirdLayerOrderFour G

/-- The residual and the established class counts fit the finite row allowance. -/
def FiniteDyadicNoncentralFourResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicNoncentralFourResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) + 2 ^ (u - 468)) ≤ 2 ^ u

/-- The original rows follow from a budget with no noncentral order-four third layer. -/
theorem twoGroupCount_of_finiteDyadicNoncentralFourResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicNoncentralFourResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicNoncentralFourLowRankResidualBudget hn hn'
  let C (b : Bool) := if b then HasNoncentralElementaryThirdLayerOrderFourHighRank
    else FiniteDyadicNoncentralFourResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := FiniteDyadicNoncentralFourLowRankResidual)
    (fun G hG h => by
      by_cases h₄ : HasNoncentralThirdLayerOrderFour G
      · have hele := (noncentralThirdLayerOrderFour_elementary_or_cyclic h₄).resolve_right
          (fun he => h.1.2 ⟨h₄.1, h₄.2, he⟩)
        obtain hhigh | htwo | hcyc := noncentralThirdLayerOrderFour_cover hG h₄
        · exact ⟨true, hhigh, hele⟩
        · exact (h.2 htwo).elim
        · exact (h.1.2 hcyc).elim
      · exact ⟨false, h, h₄⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith FiniteDyadicNoncentralFourLowRankResidual (2 ^ n) ≤
    gWith HasNoncentralElementaryThirdLayerOrderFourHighRank (2 ^ n) +
      gWith FiniteDyadicNoncentralFourResidual (2 ^ n) at hsum
  have hC := gWith_noncentralElementaryThirdLayerOrderFourHighRank_le_finite n hn hn'
  unfold FiniteDyadicNoncentralFourResidualBudget at hbudget
  unfold FiniteDyadicNoncentralFourLowRankResidualBudget
  omega

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicNoncentralFourResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicNoncentralFourResidualBudget
