module

public import Erdos1160.FiniteCentralThirdLayerFourRankThree
public import Erdos1160.FiniteDyadicTableReduction
public import Erdos1160.HigmanCentralElementaryThirdLayerFourTail
public import Erdos1160.HigmanFiniteRankTwoFour

/-!
# First finite dyadic rows after the central elementary order-four count
-/

@[expose] public section

namespace Erdos1160

open Subgroup Higman

/-- Groups with a noncentral second layer and third layer of order at least four,
excluding the central elementary third layers of order four. -/
def FiniteDyadicElementaryFourResidual (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  ¬ R ≤ center G ∧ 4 ≤ Nat.card (exponentTwoLayer R) ∧
    ¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour G

/-- The remaining group count and the verified contributions fit the row allowance. -/
def FiniteDyadicElementaryFourResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicElementaryFourResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15)) ≤ 2 ^ u

/-- Every central elementary third layer of order four is already counted in the five finite rows. -/
theorem finiteDyadicResidualBudget_of_elementaryFour {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicElementaryFourResidualBudget n) : FiniteDyadicResidualBudget n := by
  let C : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasCentralThirdLayerFourLargeScalar, HasCentralThirdLayerFourRankTwo, FiniteDyadicElementaryFourResidual]
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → FiniteDyadicResidual G → ∃ i, C i G := by
    intro G _ hG
    by_cases hE : HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour G
    · rcases centralElementaryThirdLayerOrderFour_cover hE with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact (hG.2.2 (Or.inl h)).elim
      · exact (hG.2.2 (Or.inr h)).elim
    · exact ⟨2, hG.1, hG.2.1, hE⟩
  have hsum : gWith FiniteDyadicResidual (2 ^ n) ≤
      gWith HasCentralThirdLayerFourLargeScalar (2 ^ n) + gWith HasCentralThirdLayerFourRankTwo (2 ^ n) +
        gWith FiniteDyadicElementaryFourResidual (2 ^ n) := by
    simpa [C, Fin.sum_univ_succ, Nat.add_assoc] using gWith_le_sum_of_order_cover C hcover
  have hlarge := gWith_centralThirdLayerFourLargeScalar_le_finite_rows hn hn'
  have htwo := central_thirdLayer_four_rankTwo_classes_le_row_budget n hn hn'
  unfold FiniteDyadicElementaryFourResidualBudget at hbudget
  unfold FiniteDyadicResidualBudget
  omega

/-- The first five dyadic bounds follow from the residual with all central elementary
third layers of order four removed. -/
theorem twoGroupCount_of_finiteDyadicElementaryFourResidualBudget {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicElementaryFourResidualBudget n) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n :=
  twoGroupCount_of_finiteDyadicResidualBudget hn hn' (finiteDyadicResidualBudget_of_elementaryFour hn hn' hbudget)

/-- Assemble the dyadic table with the narrowed first-five-row residual. -/
theorem twoGroupCountsBelow_256_of_elementaryFour_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicElementaryFourResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith (fun G => Table255Residual G ∧ ¬ Higman.HasCentralElementarySquares G) (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876) : TwoGroupCountsBelow 256 :=
  twoGroupCountsBelow_256_of_residual_rows
    (fun n hn hn' => finiteDyadicResidualBudget_of_elementaryFour hn hn' (hfirst n hn hn')) hmiddle hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_elementaryFour_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_elementaryFour_residual_rows
