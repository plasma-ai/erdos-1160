module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2100And2700

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2100And2700
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter2940
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order3780NonsolvableCount

/-!
# Counting order 3780 in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The 15 orders remaining after charging the nonsolvable classes at order 3780. -/
def finiteSeedTwelveNonsolvableAfter3780Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2100And2700Orders.erase 3780

private theorem nonsolvable_sum_le_of_after_order3780
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3780Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009410738520) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2100And2700Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009412267800 := by
  have hmem : 3780 ∈ finiteSeedTwelveNonsolvableAfter2100And2700Orders := by decide +kernel
  rw [← sum_erase_add _ _ hmem]
  exact (Nat.add_le_add h gWith_order3780_nonsolvable_le).trans_eq (by decide)

/-- The exponent-twelve comparison follows from the remaining 15 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order3780
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3780Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      175997185009410738520) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_orders2100_and_2700
    (nonsolvable_sum_le_of_after_order3780 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3780' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order3780
