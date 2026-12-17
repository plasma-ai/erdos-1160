module

public import Erdos1160.CumulativeThirteenResidualSubtotal
public import Erdos1160.SeedThirteenAfterProperRadicals

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem remaining_subset_properLiftOrders : remainingEvenNonsolvableLedger ⊆ properLiftOrders := by
  decide +kernel

private theorem nonsolvable_ledger_le_of_radical_free
    (h : (∑ n ∈ remainingEvenNonsolvableLedger, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924790121779743550353) :
    (∑ n ∈ remainingEvenNonsolvableLedger, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369 :=
  (nonsolvable_sum_le_radical_free_add_properLiftCost_of_subset _ remaining_subset_properLiftOrders).trans
    ((Nat.add_le_add_right h _).trans_eq (by decide))

/-- After bounding the contributions with a nontrivial solvable radical, the
exponent-thirteen cumulative comparison only needs the radical-free subtotal. -/
theorem finiteCumulative_fourteen_of_radical_free_ledger
    (h : (∑ n ∈ remainingEvenNonsolvableLedger, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924790121779743550353) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_residual (residual_sum_le (nonsolvable_ledger_le_of_radical_free h))

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_radical_free_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_radical_free_ledger
