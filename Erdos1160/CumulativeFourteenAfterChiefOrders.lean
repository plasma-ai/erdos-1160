module

public import Erdos1160.CumulativeFourteenRemainingWeighted
public import Erdos1160.SeedFourteenChiefSubtotal

public section

open Finset

namespace Erdos1160.SeedFourteen

private theorem after_chief_budget (s : Finset ℕ) (v : ℕ)
    (h : 2 * ((∑ n ∈ s \ certifiedChiefOrders, gWith (fun G => Group.IsSolvable G) n) + v) ≤ 10046689690683980176608253807416852054) :
    2 * ((∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + v) ≤ 14204116627634695370438842375944862976 := by
  let f := gWith (fun G => Group.IsSolvable G)
  have hs := sum_inter_add_sum_sdiff s certifiedChiefOrders f
  have hc := (sum_le_sum_of_subset (f := f)
    (inter_subset_right : s ∩ certifiedChiefOrders ⊆ certifiedChiefOrders)).trans certifiedChiefOrders_sum_le
  change 2 * ((∑ n ∈ s \ certifiedChiefOrders, f n) + v) ≤ _ at h
  change 2 * ((∑ n ∈ s, f n) + v) ≤ _
  omega

/-- The weighted comparison after subtracting the certified solvable subtotal. -/
theorem finiteCumulative_fifteen_of_after_chief_orders
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ (solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders,
      gWith (fun G => Group.IsSolvable G) n) + (∑ n ∈ nonsolvableResidual \ certifiedTransferOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 10046689690683980176608253807416852054) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_remaining_weighted hprev (after_chief_budget _ _ h₁₄)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_chief_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_chief_orders
