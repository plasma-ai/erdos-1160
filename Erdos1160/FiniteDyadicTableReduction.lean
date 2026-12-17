module

public import Erdos1160.DyadicPowers
public import Erdos1160.FiniteDyadicResidualRows
public import Erdos1160.Table255ResidualCoverage

@[expose] public section

namespace Erdos1160

/-- Use the verified class counts at both ends of `TwoGroupCountsBelow 256`.
The middle rows retain their original count hypotheses. -/
theorem twoGroupCountsBelow_256_of_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith (fun G => Table255Residual G ∧ ¬ Higman.HasCentralElementarySquares G) (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876) : TwoGroupCountsBelow 256 := by
  intro n hn _ hn'
  by_cases hfirstRow : n ≤ 51
  · exact twoGroupCount_of_finiteDyadicResidualBudget hn hfirstRow (hfirst n hn hfirstRow)
  by_cases hlastRow : n = 255
  · subst n
    exact twoGroupBound_255_of_remaining_rank_profiles hlast
  · exact hmiddle n (by omega) (by omega)

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_residual_rows
