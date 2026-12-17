module

public import Erdos1160.CumulativeFourteenAfterTransfer
public import Erdos1160.Order12288Count
import all Erdos1160.CumulativeFourteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedFourteen

/-- The comparisons through exponent fourteen follow from the preceding
cumulative residual bound and the weighted family sums after the transfer counts. -/
theorem finiteCumulative_fifteen_of_remaining_weighted
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ solvableResidual \ certifiedTransferOrders, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual \ certifiedTransferOrders, gWith (fun G => ¬ Group.IsSolvable G) n)) ≤
      14204116627634695370438842375944862976) : FiniteCumulative 15 := by
  have hcharge := charge_transfer_orders solvableResidual nonsolvableResidual certifiedTransferOrders
  have hcount := certifiedTransferOrders_sum_le hprev
  have hsum := (Nat.add_le_add h₁₄ order12288_count_le).trans_eq
    (by decide : 14204116627634695370438842375944862976 + 1981471986697721940277116833451999232 =
      16185588614332417310715959209396862208)
  exact finiteCumulative_fifteen_of_weighted_families
    (SeedThirteen.finiteCumulative_fourteen_of_residual hprev)
    (preceding_without_predecessor_le hprev) (transfer_budget hcharge hcount hsum)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_weighted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_weighted
