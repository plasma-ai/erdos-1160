module

public import Erdos1160.Definitions
import Erdos1160.CumulativeEightDyadicGapSharp
import Erdos1160.OrderTwoFiftySixImprovedDyadicGap

/-!
# Strict cumulative comparison at exponent eight
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The number of groups of order 256 exceeds the number at all smaller orders combined. -/
theorem cumulative_eight_proved : ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) :=
  cumulative_eight_of_gap_ge_27987 ((by decide : 27987 ≤ 28193).trans Higman.order256_dyadic_gap_ge_28193)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eight_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eight_proved
