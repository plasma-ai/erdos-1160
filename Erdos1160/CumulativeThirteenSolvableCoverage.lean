module

public import Erdos1160.CumulativeThirteenAfter5376And6912
public import Erdos1160.SolvableResidualCoverage
import all Erdos1160.CumulativeThirteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedThirteen

private def unchargedSolvableOrders (s : Finset ℕ) :=
  ((((((s \ coveredSolvableOrders) \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \
    {4608}) \ {5376, 6912}

private theorem uncharged_subset {s t : Finset ℕ} (h : s ⊆ t) :
    unchargedSolvableOrders s ⊆ unchargedSolvableOrders t := by
  unfold unchargedSolvableOrders
  repeat' apply sdiff_subset_sdiff_left
  exact h

private theorem uncharged_empty {s t : Finset ℕ} (h : s ⊆ t)
    (ht : unchargedSolvableOrders t = ∅) : unchargedSolvableOrders s = ∅ :=
  subset_empty.mp (Finset.Subset.trans (uncharged_subset h) ht.subset)

private theorem listed_uncharged_empty : unchargedSolvableOrders solvableResidualOrders = ∅ := by
  decide +kernel

theorem remainingSolvableOrders_after_counts :
    (((((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \ {4608}) \
      {5376, 6912} = ∅ :=
  uncharged_empty solvableResidual_subset_orders listed_uncharged_empty

private theorem charge_empty {s : Finset ℕ} (hs : s = ∅) (f : ℕ → ℕ) {b k : ℕ}
    (h : b ≤ k) : (∑ n ∈ s, f n) + b ≤ k := by
  simpa only [hs, sum_empty, Nat.zero_add] using h

theorem finiteCumulative_fourteen_of_nonsolvable_remainder
    (h : (∑ n ∈ (remainingNonsolvableOrders.filter Even) \ evenNonsolvableBlock,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1380473413443394407111524867) :
    FiniteCumulative 14 := by
  exact finiteCumulative_fourteen_of_after5376_and_6912
    (charge_empty remainingSolvableOrders_after_counts _ h)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_nonsolvable_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_nonsolvable_remainder
