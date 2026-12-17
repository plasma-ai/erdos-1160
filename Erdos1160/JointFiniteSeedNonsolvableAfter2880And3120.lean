module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3360And3600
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
# Charging orders 2880 and 3120 in the exponent-twelve comparison
-/

public section

open Finset

namespace Erdos1160

/-- The two orders still needed for the exponent-twelve nonsolvable subtotal. -/
def finiteSeedTwelveNonsolvableAfter2880And3120Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3360And3600Orders \ {2880, 3120}

/-- The exponent-twelve comparison from the remaining two nonsolvable counts. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders2880_and_3120
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2880And3120Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 121213970505980707180) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_orders3360_and_3600
  have hsub : ({2880, 3120} : Finset ℕ) ⊆ finiteSeedTwelveNonsolvableAfter3360And3600Orders := by
    decide +kernel
  rw [← sum_sdiff hsub, sum_pair (by decide : 2880 ≠ 3120)]
  change ((∑ n ∈ finiteSeedTwelveNonsolvableAfter2880And3120Orders,
        gWith (fun G => ¬ Group.IsSolvable G) n) +
      (gWith (fun G => ¬ Group.IsSolvable G) 2880 + gWith (fun G => ¬ Group.IsSolvable G) 3120)) ≤
    121860812617356830572
  have h2880 := gWith_order2880_nonsolvable_le
  have h3120 := gWith_order3120_nonsolvable_le
  omega

end Erdos1160
