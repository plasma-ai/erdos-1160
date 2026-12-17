module

public import Erdos1160.FiniteDyadicCyclicAndElementaryEightResidual
public import Erdos1160.Row255ThirdLayerPivotCount
public import Erdos1160.Table255RefinedResidual

/-!
# Dyadic count table with the verified counts at both endpoints
-/

@[expose] public section

namespace Erdos1160

/-- Assemble the finite dyadic table from the remaining first-five and last-row
classes and the original middle-row bounds. -/
theorem twoGroupCountsBelow_256_of_refined_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicCyclicAndElementaryEightResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith Table255RefinedResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553) :
    TwoGroupCountsBelow 256 := by
  intro n hn _ hn'
  by_cases hearly : n ≤ 51
  · exact twoGroupCount_of_finiteDyadicCyclicAndElementaryEightResidualBudget hn hearly (hfirst n hn hearly)
  by_cases hlastRow : n = 255
  · subst n
    exact twoGroupBound_255_of_refined_residual Higman.noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le hlast
  · exact hmiddle n (by omega) (by omega)

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_refined_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_refined_residual_rows
