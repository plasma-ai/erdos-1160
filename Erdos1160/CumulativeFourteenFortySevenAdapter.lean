module

public import Erdos1160.CumulativeFourteenWeightedFamilyCount
public import Erdos1160.CumulativeThirteenResidualSubtotal

public section

open Finset

namespace Erdos1160.SeedFourteen

/-- The two finite family subtotals supply the comparisons through exponent fourteen. -/
theorem finiteCumulative_fifteen_of_two_ledgers
    (h₁₃ : (∑ n ∈ SeedThirteen.remainingEvenNonsolvableLedger, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369)
    (h₁₄ : 2 * ((∑ n ∈ solvableResidual, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n)) + g 12288 ≤
      16209200935654439874247374091948613344) : FiniteCumulative 15 := by
  have h := SeedThirteen.residual_sum_le h₁₃
  exact finiteCumulative_fifteen_of_weighted_families
    (SeedThirteen.finiteCumulative_fourteen_of_residual h) (preceding_without_predecessor_le h) h₁₄

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_two_ledgers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_two_ledgers
