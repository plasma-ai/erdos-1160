module

public import Erdos1160.CumulativeThirteenAfter4608
public import Erdos1160.SeedThirteenEvenNonsolvableBlock

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_even_nonsolvable_block (R : Finset ℕ) (a : ℕ)
    (h : a + (∑ n ∈ R \ evenNonsolvableBlock, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1417857962486003721049591598) :
    a + (∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1417857962489201718991266758 := by
  have hsum := nonsolvable_sum_le_after_evenNonsolvableBlock R
  omega

/-- Charge the thirty checked even orders in the nonsolvable subtotal. -/
theorem finiteCumulative_fourteen_of_after_evenNonsolvableBlock
    (h : (∑ n ∈ ((((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \ {4608},
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ (remainingNonsolvableOrders.filter Even) \ evenNonsolvableBlock,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1417857962486003721049591598) :
    FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after4608
  exact charge_even_nonsolvable_block _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after_evenNonsolvableBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after_evenNonsolvableBlock
