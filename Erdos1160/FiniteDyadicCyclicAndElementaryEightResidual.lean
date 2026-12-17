module

public import Erdos1160.CentralCyclicThirdLayerFiniteCount
public import Erdos1160.FiniteCentralCyclicThirdLayerFour
public import Erdos1160.HigmanCentralElementaryThirdLayerEightFinite
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the larger central third-layer counts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The remaining groups after counting central elementary third layers of order eight
and central cyclic third layers of order at least eight. -/
def FiniteDyadicCyclicAndElementaryEightResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicCentralFourResidual G ∧
    ¬ HasCentralCyclicThirdLayerAtLeastEight G ∧
    ¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight G

/-- The remaining groups and the established class counts fit the finite row allowance. -/
def FiniteDyadicCyclicAndElementaryEightResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicCyclicAndElementaryEightResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5)) ≤ 2 ^ u

/-- The smaller residual supplies the original remaining-group budget. -/
theorem finiteDyadicCentralFourResidualBudget_of_cyclicAndElementaryEight {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicCyclicAndElementaryEightResidualBudget n) : FiniteDyadicCentralFourResidualBudget n := by
  let C : Fin 3 → FiniteGrp.{0} → Prop := ![HasCentralCyclicThirdLayerAtLeastEight,
    HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight, FiniteDyadicCyclicAndElementaryEightResidual]
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → FiniteDyadicCentralFourResidual G → ∃ i, C i G := by
    intro G _ hG
    by_cases hsq : HasCentralCyclicThirdLayerAtLeastEight G
    · exact ⟨0, hsq⟩
    by_cases hE : HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight G
    · exact ⟨1, hE⟩
    · exact ⟨2, hG, hsq, hE⟩
  have hsum : gWith FiniteDyadicCentralFourResidual (2 ^ n) ≤
      gWith HasCentralCyclicThirdLayerAtLeastEight (2 ^ n) +
        gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight (2 ^ n) +
        gWith FiniteDyadicCyclicAndElementaryEightResidual (2 ^ n) := by
    simpa [C, Fin.sum_univ_succ, Nat.add_assoc] using gWith_le_sum_of_order_cover C hcover
  have hsq := centralCyclicThirdLayerAtLeastEight_count_le_finite_rows hn hn'
  have hE := gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_finite n hn hn'
  unfold FiniteDyadicCyclicAndElementaryEightResidualBudget at hbudget
  unfold FiniteDyadicCentralFourResidualBudget
  omega

/-- The first five original dyadic bounds follow from the narrowed group counts. -/
theorem twoGroupCount_of_finiteDyadicCyclicAndElementaryEightResidualBudget {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicCyclicAndElementaryEightResidualBudget n) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n :=
  twoGroupCount_of_finiteDyadicCentralFourResidualBudget hn hn'
    (finiteDyadicCentralFourResidualBudget_of_cyclicAndElementaryEight hn hn' hbudget)

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicCyclicAndElementaryEightResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicCyclicAndElementaryEightResidualBudget
