module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2880And3120
import all Erdos1160.JointFiniteSeedNonsolvableAfter2880And3120
import Erdos1160.Order3024NonsolvableCount
import all Erdos1160.JointFiniteSeedNonsolvableAfter3360And3600
import Erdos1160.Order2880NonsolvableCount
import Erdos1160.Order3120NonsolvableCount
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
# Charging order 3024 in the exponent-twelve comparison
-/

public section

open Finset

namespace Erdos1160

/-- The exponent-twelve comparison from the remaining order-4032 nonsolvable count. -/
theorem finiteCumulative_thirteen_of_order4032_nonsolvable_le
    (h : gWith (fun G => ¬ Group.IsSolvable G) 4032 ≤ 103793557804912649452) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_orders2880_and_3120
  have horders : finiteSeedTwelveNonsolvableAfter2880And3120Orders = {3024, 4032} := by
    decide +kernel
  rw [horders, sum_pair (by decide : 3024 ≠ 4032)]
  exact (Nat.add_le_add gWith_order3024_nonsolvable_le h).trans_eq (by decide)

end Erdos1160
