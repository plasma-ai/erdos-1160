module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3780

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2100And2700
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter2940
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableAfter3780
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order2400NonsolvableCount
import Erdos1160.Order3300NonsolvableCount
import Erdos1160.Order3696Count

/-!
# Counting orders 2400, 3300 and 3696 in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

private def countedOrders : Finset ℕ := {2400, 3300, 3696}

/-- The 12 orders remaining after charging the nonsolvable classes at orders 2400, 3300 and 3696. -/
def finiteSeedTwelveNonsolvableAfter2400And3300And3696Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3780Orders \ countedOrders

private theorem nonsolvable_sum_le_of_after_orders2400_and_3300_and_3696
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2400And3300And3696Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997184956814201496) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter3780Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009410738520 := by
  have hsub : countedOrders ⊆ finiteSeedTwelveNonsolvableAfter3780Orders := by decide +kernel
  have hsum : (∑ n ∈ countedOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 52596537024 := by
    simp only [countedOrders, sum_insert (by decide : 2400 ∉ ({3300, 3696} : Finset ℕ)),
      sum_insert (by decide : 3300 ∉ ({3696} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add gWith_order2400_nonsolvable_le
      (Nat.add_le_add gWith_order3300_nonsolvable_le gWith_order3696_nonsolvable_le)
  rw [← sum_sdiff hsub]
  exact (Nat.add_le_add h hsum).trans_eq (by decide)

/-- The exponent-twelve comparison follows from the remaining 12 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders2400_and_3300_and_3696
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2400And3300And3696Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997184956814201496) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order3780
    (nonsolvable_sum_le_of_after_orders2400_and_3300_and_3696 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2400_and_3300_and_3696' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2400_and_3300_and_3696
