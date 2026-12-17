module

public import Erdos1160.CumulativeThirteenAfter6144
public import Erdos1160.Order6400ChiefCount
public import Erdos1160.Order7680Count
import all Erdos1160.CumulativeThirteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_two_solvable_rows (s : Finset ℕ) (b : ℕ)
    (h : (∑ n ∈ s \ {6400, 7680}, gWith (fun G => Group.IsSolvable G) n) + b ≤
      1452956607266088712726127558) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + b ≤ 1458851379151604969282638072 := by
  let A : Finset ℕ := {6400, 7680}
  let cap (n : ℕ) := if n = 6400 then 1353414303767014025358642 else 4541357581749242531151872
  have hrem := remove_bounded_orders s A (gWith (fun G => Group.IsSolvable G)) cap (by
    intro n hn
    have hn' : n = 6400 ∨ n = 7680 := by simpa only [A, mem_insert, mem_singleton] using hn
    rcases hn' with rfl | rfl
    · simpa only [cap, ite_true] using solvable_6400
    · simpa only [cap, ite_eq_right (by decide : (7680 : ℕ) ≠ 6400)] using gWith_order7680_solvable_le)
  have hcap : (∑ n ∈ A, cap n) = 5894771885516256556510514 := by decide +kernel
  rw [hcap] at hrem
  change (∑ n ∈ s \ A, gWith (fun G => Group.IsSolvable G) n) + b ≤ _ at h
  omega

/-- The exponent-thirteen comparison leaves three solvable orders and the even nonsolvable orders. -/
theorem finiteCumulative_fourteen_of_after6400_and_7680
    (h : (∑ n ∈ (((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680},
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1452956607266088712726127558) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after6144
  exact charge_two_solvable_rows _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after6400_and_7680' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after6400_and_7680
