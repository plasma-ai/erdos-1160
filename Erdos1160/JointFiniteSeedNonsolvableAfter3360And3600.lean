module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2520And3240And3528
import all Erdos1160.JointFiniteSeedNonsolvableAfter2520And3240And3528
import Erdos1160.Order3360NonsolvableCount
import Erdos1160.Order3600Count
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
# Charging orders 3360 and 3600 in the exponent-twelve comparison
-/

public section

open Finset

namespace Erdos1160

/-- The four orders still needed for the exponent-twelve nonsolvable subtotal. -/
def finiteSeedTwelveNonsolvableAfter3360And3600Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2520And3240And3528Orders \ {3360, 3600}

/-- The exponent-twelve comparison from the remaining four nonsolvable counts. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders3360_and_3600
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3360And3600Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 121860812617356830572) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_orders2520_3240_and_3528
  have hsub : ({3360, 3600} : Finset ℕ) ⊆ finiteSeedTwelveNonsolvableAfter2520And3240And3528Orders := by
    decide +kernel
  rw [← sum_sdiff hsub, sum_pair (by decide : 3360 ≠ 3600)]
  change ((∑ n ∈ finiteSeedTwelveNonsolvableAfter3360And3600Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) +
      (gWith (fun G => ¬ Group.IsSolvable G) 3360 + gWith (fun G => ¬ Group.IsSolvable G) 3600)) ≤
    121861105417151500705
  have h3360 := gWith_order3360_nonsolvable_le
  have h3600 := gWith_order3600_nonsolvable_le
  omega

end Erdos1160
