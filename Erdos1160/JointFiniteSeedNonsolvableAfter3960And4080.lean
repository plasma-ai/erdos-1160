module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2160

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2100And2700
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter2400And3300And3696
import all Erdos1160.JointFiniteSeedNonsolvableAfter2940
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableAfter3780
import all Erdos1160.JointFiniteSeedNonsolvablePermutationResidual
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order3960NonsolvableCount
import Erdos1160.Order4080Count

/-!
# Charging the nonsolvable classes at orders 3960 and 4080
-/

public section

open Finset

namespace Erdos1160

private def countedOrders : Finset ℕ := {3960, 4080}

/-- The eight full nonsolvable rows apart from the separate simple order-2520 estimate. -/
def finiteSeedTwelveNonsolvableAfter3960And4080Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableNonPermutationOrders \ countedOrders

/-- The exponent-twelve comparison follows from the remaining simple
classes at order 2520 and the nonsolvable subtotal over eight other orders. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders3960_and_4080
    (h : gWith Order2520SimpleWithoutIndexSeven 2520 +
      (∑ n ∈ finiteSeedTwelveNonsolvableAfter3960And4080Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 167005815440235994921) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_order2160
  have hsub : countedOrders ⊆ finiteSeedTwelveNonsolvableNonPermutationOrders := by decide +kernel
  have hsum : (∑ n ∈ countedOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 20934376853648 := by
    simp only [countedOrders, sum_insert (by decide : 3960 ∉ ({4080} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add gWith_order3960_nonsolvable_le gWith_order4080_nonsolvable_le
  rw [← sum_sdiff hsub]
  change gWith Order2520SimpleWithoutIndexSeven 2520 +
    ((∑ n ∈ finiteSeedTwelveNonsolvableAfter3960And4080Orders, gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ countedOrders, gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 167005836374612848569
  omega

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders3960_and_4080' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders3960_and_4080
