module

public import Erdos1160.CumulativeTwelveRemainingSolvableAdapter
public import Erdos1160.JointFiniteSeedAfterAbelianRankFiveKernels
public import Erdos1160.JointFiniteSeedNonsolvableAfterElevenFixedOrders

import all Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
import all Erdos1160.JointFiniteSeedNonsolvableAfter2184And2200
import all Erdos1160.JointFiniteSeedNonsolvableAfter2352And3000
import all Erdos1160.JointFiniteSeedNonsolvableAfter2448
import all Erdos1160.JointFiniteSeedNonsolvableAfter2976
import all Erdos1160.JointFiniteSeedNonsolvableAfter3420
import all Erdos1160.JointFiniteSeedNonsolvableAfter3444
import all Erdos1160.JointFiniteSeedNonsolvableAfterElevenFixedOrders
import all Erdos1160.Order2464And3432Solvable

/-!
# The remaining nonsolvable orders for exponent twelve
-/

public section

open Finset

namespace Erdos1160

/-- The 26 orders whose nonsolvable classes still contribute to the exponent-twelve remainder. -/
def finiteSeedTwelveNonsolvableRemainingOrderTable : Finset ℕ :=
  [2080, 2100, 2160, 2268, 2400, 2520, 2700, 2800, 2808, 2880, 2940, 3024, 3120,
    3168, 3240, 3300, 3360, 3528, 3600, 3648, 3696, 3744, 3780, 3960, 4032, 4080].toFinset

private theorem nonsolvableRemainingOrders_subset_table
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable) :
    finiteSeedTwelveNonsolvableAfterElevenFixedOrders ⊆ finiteSeedTwelveNonsolvableRemainingOrderTable := by
  have htable :
      (((((cumulativeTwelveRemainingOrderTable \ {2184, 2200}).erase 2976 \ {2352, 3000}).erase
        2448).erase 3444).erase 3420) \ cumulativeTwelveElevenFixedOrders =
        finiteSeedTwelveNonsolvableRemainingOrderTable := by decide +kernel
  rw [← htable]
  refine sdiff_subset_sdiff (erase_subset_erase _ (erase_subset_erase _ (erase_subset_erase _ ?_)))
    (Subset.refl _)
  exact sdiff_subset_sdiff (erase_subset_erase _ (sdiff_subset_sdiff hsub (Subset.refl _)))
    (Subset.refl _)

/-- The exponent-twelve comparison follows from the nonsolvable subtotal on the explicit table. -/
theorem finiteCumulative_thirteen_of_nonsolvable_remaining_orders_of_subset
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable)
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableRemainingOrderTable, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_twice_sixty_prime_orders
    (finiteSeedTwelve_sum_le_of_nonsolvable_complement_of_subset hsub
      (finiteSeedTwelve_nonsolvable_sum_le_after_elevenFixedOrders
        ((sum_le_sum_of_subset (nonsolvableRemainingOrders_subset_table hsub)).trans h)))

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_remaining_orders_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_remaining_orders_of_subset
