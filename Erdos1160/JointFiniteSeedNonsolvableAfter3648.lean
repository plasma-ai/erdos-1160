module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order3648Solvable

/-!
# Removing order 3648 from the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 22 remaining orders after removing the solvable order 3648. -/
def finiteSeedTwelveNonsolvableAfter3648Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders.erase 3648

private theorem nonsolvable_sum_le_of_after_order3648
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3648Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hmem : 3648 ∈ finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem, gWith_order3648_nonsolvable_eq_zero, Nat.add_zero]
  exact h

/-- The exponent-twelve comparison follows from the remaining 22 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order3648_of_subset
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable)
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3648Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_orders2080_and_2800_and_2808_of_subset hsub
    (nonsolvable_sum_le_of_after_order3648 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3648_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3648_of_subset
