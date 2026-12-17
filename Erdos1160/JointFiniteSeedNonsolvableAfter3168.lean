module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3744

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order3168Solvable

/-!
# Removing order 3168 from the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 20 remaining orders after removing the solvable order 3168. -/
def finiteSeedTwelveNonsolvableAfter3168Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3744Orders.erase 3168

private theorem nonsolvable_sum_le_of_after_order3168
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3168Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter3744Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hmem : 3168 ∈ finiteSeedTwelveNonsolvableAfter3744Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem, gWith_order3168_nonsolvable_eq_zero, Nat.add_zero]
  exact h

/-- The exponent-twelve comparison follows from the remaining 20 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order3168
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3168Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order3744
    (nonsolvable_sum_le_of_after_order3168 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3168' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3168
