module

public import Erdos1160.CumulativeElevenKnownNonsolvableCounts
public import Erdos1160.CumulativeTwelveExpandedPrime

import Erdos1160.Order1512NonsolvableCount

/-!
# The exponent-eleven comparison and the remaining finite seed
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The residual nonsolvable count is the one at order 1512. -/
theorem refinedElevenNonsolvableResidualOrders_eq :
    refinedElevenNonsolvableResidualOrders = {1512} := by
  decide +kernel

/-- The verified exponent-eleven counts supply the subtotal used at exponent twelve. -/
theorem finiteSeedElevenAfter1080_sum_le :
    ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404 := by
  apply finiteSeedEleven_sum_le_of_refined_nonsolvable_residual
  rw [refinedElevenNonsolvableResidualOrders_eq, sum_singleton]
  exact gWith_order1512_nonsolvable_le.trans (by decide)

/-- The strict cumulative comparison at exponent eleven. -/
theorem cumulative_eleven_lt_proved : ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_finiteSeedEleven_after1080_count finiteSeedElevenAfter1080_sum_le

/-- The reduced exponent-twelve subtotal and order-1024 count suffice for the finite seed. -/
theorem finiteCumulative_thirteen_of_expanded_prime_and_frattini_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterExpandedPrimeOrders, g n ≤ 419562899483436655582)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_mixed_thirty_two_residual_after1080 finiteSeedElevenAfter1080_sum_le
    (finiteSeedTwelve_sum_le_of_after_expanded_prime h12) h1024

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_lt_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_lt_proved

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_expanded_prime_and_frattini_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_expanded_prime_and_frattini_residual
