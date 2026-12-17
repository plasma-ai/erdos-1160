module

public import Erdos1160.CumulativeThirteenAfter5120And7168
public import Erdos1160.Order6144PositiveQuotientCount

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_order6144 (s : Finset ℕ) (b : ℕ)
    (h : (∑ n ∈ s \ {6144}, gWith (fun G => Group.IsSolvable G) n) + b ≤
      1458851379151604969282638072) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + b ≤ 5722238252509232750850240760 := by
  have hrow : gWith (fun G => Group.IsSolvable G) 6144 ≤ 4263386873357627781567602688 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ he => he.1) (classes_finite 6144)).trans
      order6144_positive_quotient_count_le
  rw [sdiff_singleton_eq_erase] at h
  by_cases hn : 6144 ∈ s
  · have he := sum_erase_add s (fun n => gWith (fun G => Group.IsSolvable G) n) hn
    omega
  · rw [erase_eq_of_notMem hn] at h
    omega

/-- The expenditure at order 6144 leaves five solvable orders and the even nonsolvable orders. -/
theorem finiteCumulative_fourteen_of_after6144
    (h : (∑ n ∈ ((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144},
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1458851379151604969282638072) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after5120_and_7168
  exact charge_order6144 _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after6144' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after6144
