module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3960And4080
import all Erdos1160.JointFiniteSeedNonsolvableAfter3960And4080
import all Erdos1160.JointFiniteSeedNonsolvableAfter2160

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
import Erdos1160.Order2520CompleteCount
import Erdos1160.Order3240NonsolvableCount
import Erdos1160.Order3528NonsolvableCount

/-!
# Charging orders 2520, 3240, and 3528 in the exponent-twelve comparison
-/

public section

open Finset

namespace Erdos1160

/-- The six orders still needed for the exponent-twelve nonsolvable subtotal. -/
def finiteSeedTwelveNonsolvableAfter2520And3240And3528Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3960And4080Orders \ {3240, 3528}

/-- The exponent-twelve comparison from the remaining six nonsolvable counts. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders2520_3240_and_3528
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2520And3240And3528Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 121861105417151500705) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_orders3960_and_4080
  have hsub : ({3240, 3528} : Finset ℕ) ⊆ finiteSeedTwelveNonsolvableAfter3960And4080Orders := by
    decide +kernel
  rw [← sum_sdiff hsub, sum_pair (by decide : 3240 ≠ 3528)]
  change gWith Order2520SimpleWithoutIndexSeven 2520 +
    ((∑ n ∈ finiteSeedTwelveNonsolvableAfter2520And3240And3528Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) +
      (gWith (fun G => ¬ Group.IsSolvable G) 3240 + gWith (fun G => ¬ Group.IsSolvable G) 3528)) ≤
    167005815440235994921
  have h2520 := Order2520.gWith_simple_without_index_seven_le
  have h3240 := gWith_order3240_nonsolvable_le
  have h3528 := gWith_order3528_nonsolvable_le
  omega

end Erdos1160
