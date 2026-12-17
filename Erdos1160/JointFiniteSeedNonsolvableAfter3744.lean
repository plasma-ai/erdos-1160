module

public import Erdos1160.CumulativeTwelveRemainingSolvableComplement
public import Erdos1160.JointFiniteSeedNonsolvableAfter3648

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order3744Solvable

/-!
# Removing order 3744 from the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 21 remaining orders after removing the solvable order 3744. -/
def finiteSeedTwelveNonsolvableAfter3744Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3648Orders.erase 3744

private theorem nonsolvable_sum_le_of_after_order3744
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3744Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter3648Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hmem : 3744 ∈ finiteSeedTwelveNonsolvableAfter3648Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem, gWith_order3744_nonsolvable_eq_zero, Nat.add_zero]
  exact h

/-- The exponent-twelve comparison follows from the remaining 21 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order3744
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3744Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order3648_of_subset
    finiteSeedTwelveAfterTwiceSixtyPrimeOrders_subset_table
    (nonsolvable_sum_le_of_after_order3744 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3744' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3744
