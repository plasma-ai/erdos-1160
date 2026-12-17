module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2268

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order2940NonsolvableCount

/-!
# Counting order 2940 in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 18 orders remaining after charging the nonsolvable classes at order 2940. -/
def finiteSeedTwelveNonsolvableAfter2940Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2268Orders.erase 2940

private theorem nonsolvable_sum_le_of_after_order2940
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2940Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009419590201) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2268Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009419766661 := by
  have hmem : 2940 ∈ finiteSeedTwelveNonsolvableAfter2268Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem]
  exact (Nat.add_le_add h gWith_order2940_nonsolvable_le).trans_eq (by decide)

/-- The exponent-twelve comparison follows from the remaining 18 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order2940
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2940Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009419590201) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order2268
    (nonsolvable_sum_le_of_after_order2940 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2940' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2940
