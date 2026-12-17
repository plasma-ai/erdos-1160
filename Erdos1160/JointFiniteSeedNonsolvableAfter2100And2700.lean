module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2940

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter2940
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order2100NonsolvableCount
import Erdos1160.Order2700NonsolvableCount

/-!
# Counting orders 2100 and 2700 in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

private def countedOrders : Finset ℕ := {2100, 2700}

/-- The 16 orders remaining after charging the nonsolvable classes at orders 2100 and 2700. -/
def finiteSeedTwelveNonsolvableAfter2100And2700Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2940Orders \ countedOrders

private theorem nonsolvable_sum_le_of_after_orders2100_and_2700
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2100And2700Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009412267800) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2940Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009419590201 := by
  have hsub : countedOrders ⊆ finiteSeedTwelveNonsolvableAfter2940Orders := by decide +kernel
  have hsum : (∑ n ∈ countedOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 7322401 := by
    simp only [countedOrders, sum_insert (by decide : 2100 ∉ ({2700} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add gWith_order2100_nonsolvable_le gWith_order2700_nonsolvable_le
  rw [← sum_sdiff hsub]
  exact (Nat.add_le_add h hsum).trans_eq (by decide)

/-- The exponent-twelve comparison follows from the remaining 16 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders2100_and_2700
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2100And2700Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997185009412267800) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_after_order2940
    (nonsolvable_sum_le_of_after_orders2100_and_2700 h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2100_and_2700' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2100_and_2700
