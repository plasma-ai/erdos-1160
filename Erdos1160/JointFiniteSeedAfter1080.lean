module

public import Erdos1160.JointFiniteSeedMixedThirtyTwo

import all Erdos1160.CumulativeElevenResidualBudget
import all Erdos1160.CumulativeElevenUpperHalfRegular
import Erdos1160.Order1080Count

/-!
# The finite seed after counting groups of order 1080
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The upper-half orders still needed at exponent eleven after counting order 1080. -/
def finiteSeedElevenAfter1080Orders : Finset ℕ := finiteSeedElevenOrders.erase 1080

set_option maxRecDepth 4000 in
private theorem order1080_mem_finiteSeedElevenOrders : 1080 ∈ finiteSeedElevenOrders := by
  simp only [finiteSeedElevenOrders, cumulativeElevenRemainingOrders,
    cumulativeElevenOutstandingWithoutFourMixedOrders, cumulativeElevenOutstandingWithout1600And1728,
    cumulativeElevenOutstandingOrders, cumulativeElevenResidualOrders, countedOrders,
    mem_sdiff, mem_filter, mem_erase, mem_Ico]
  decide +kernel

private theorem finiteSeed_sum_le_of_erase (orders remaining : Finset ℕ) (count : ℕ → ℕ)
    (n remainingCap rowCap cap : ℕ) (hn : n ∈ orders) (herase : remaining = orders.erase n)
    (h : ∑ j ∈ remaining, count j ≤ remainingCap) (hrow : count n ≤ rowCap)
    (hcap : remainingCap + rowCap = cap) : ∑ j ∈ orders, count j ≤ cap := by
  subst remaining
  exact (sum_erase_add orders count hn).symm.trans_le ((Nat.add_le_add h hrow).trans_eq hcap)

private theorem finiteSeedEleven_sum_le_of_after1080
    (h : ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404) :
    ∑ n ∈ finiteSeedElevenOrders, g n ≤ 381279205683300 :=
  finiteSeed_sum_le_of_erase finiteSeedElevenOrders finiteSeedElevenAfter1080Orders g
    1080 376240727233404 5038478449896 381279205683300 order1080_mem_finiteSeedElevenOrders
    rfl h g_order1080_le (by decide)

/-- The ten remaining upper-half counts imply the exponent-eleven comparison. -/
theorem cumulative_eleven_of_finiteSeedEleven_after1080_count
    (h : ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_finiteSeedEleven_count (finiteSeedEleven_sum_le_of_after1080 h)

/-- The order-1080 bound reduces the exponent-eleven premise of the mixed
order-32 Frattini comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_mixed_thirty_two_residual_after1080
    (h11 : ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404)
    (h12 : ∑ n ∈ finiteSeedTwelveOrders, g n ≤ 419563840056492951174)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_mixed_thirty_two_residual
    (finiteSeedEleven_sum_le_of_after1080 h11) h12 h1024

end Erdos1160

/--
info: 'Erdos1160.cumulative_eleven_of_finiteSeedEleven_after1080_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_finiteSeedEleven_after1080_count

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_mixed_thirty_two_residual_after1080' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_mixed_thirty_two_residual_after1080
