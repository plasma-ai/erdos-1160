module

public import Erdos1160.CumulativeFourteenAfterSolvableRows
public import Erdos1160.SeedFourteenSolvableResidualCoverage

public section

open Finset

namespace Erdos1160.SeedFourteen

theorem solvableResidual_after_chief_subset :
    (solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders ⊆ remainingSolvableOrders := by
  have h : (solvableResidualOrders \ certifiedTransferOrders) \ certifiedChiefOrders ⊆ remainingSolvableOrders := by
    decide +kernel
  intro n hn
  obtain ⟨hn, hchief⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hn, htransfer⟩ := Finset.mem_sdiff.mp hn
  exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨solvableResidual_subset_orders hn, htransfer⟩, hchief⟩)

/-- The exponent-fourteen weighted comparison now needs only its nonsolvable residue. -/
theorem finiteCumulative_fifteen_of_remaining_nonsolvable
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (hn : 2 * (∑ n ∈ ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 7819138794022460029327228273494592776) :
    FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_nonsolvable_rows_of_solvable_cover hprev solvableResidual_after_chief_subset hn

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_nonsolvable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_nonsolvable
