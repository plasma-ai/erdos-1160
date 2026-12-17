module

public import Erdos1160.CumulativeThirteenAfter6400And7680
public import Erdos1160.Order4608CoreCount
import all Erdos1160.CumulativeThirteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_order4608 (s : Finset ℕ) (b : ℕ)
    (h : (∑ n ∈ s \ {4608}, gWith (fun G => Group.IsSolvable G) n) + b ≤
      1417857962489201718991266758) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + b ≤ 1452956607266088712726127558 := by
  let A : Finset ℕ := {4608}
  let cap (_ : ℕ) := 35098644776886993734860800
  have hrem := remove_bounded_orders s A (gWith (fun G => Group.IsSolvable G)) cap (by
    intro n hn
    have hn' : n = 4608 := mem_singleton.mp hn
    subst n
    exact order4608_solvable_count_le)
  have hcap : (∑ n ∈ A, cap n) = 35098644776886993734860800 := by decide
  rw [hcap] at hrem
  change (∑ n ∈ s \ A, gWith (fun G => Group.IsSolvable G) n) + b ≤ _ at h
  omega

/-- The two remaining solvable orders share the allowance with the even nonsolvable rows. -/
theorem finiteCumulative_fourteen_of_after4608
    (h : (∑ n ∈ ((((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \ {4608},
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1417857962489201718991266758) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after6400_and_7680
  exact charge_order4608 _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after4608' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after4608
