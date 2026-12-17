module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3168

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order2268ModelBudget

/-!
# Counting order 2268 in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 19 orders remaining after charging the nonsolvable classes at order 2268. -/
def finiteSeedTwelveNonsolvableAfter2268Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3168Orders.erase 2268

private theorem nonsolvable_sum_le_of_after_order2268
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2268Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009419766661) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter3168Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hmem : 2268 ∈ finiteSeedTwelveNonsolvableAfter3168Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem]
  exact (Nat.add_le_add h gWith_order2268_nonsolvable_le).trans_eq (by decide)

/-- The exponent-twelve comparison follows from the remaining 19 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order2268
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2268Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009419766661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order3168
    (nonsolvable_sum_le_of_after_order2268 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2268' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2268
