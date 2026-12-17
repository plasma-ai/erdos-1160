module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3024
public import Erdos1160.Order4032NonsolvableCount

/-!
# The strict cumulative comparison through exponent twelve
-/

public section

open Finset

namespace Erdos1160

/-- The nonsolvable order-4032 count completes the finite comparison through twelve. -/
theorem finiteCumulative_thirteen : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_order4032_nonsolvable_le (gWith_order4032_nonsolvable_le.trans (by decide))

/-- The strict cumulative comparison at exponent twelve. -/
theorem cumulative_twelve_lt_proved : ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12) :=
  finiteCumulative_thirteen 12 (by decide) (by decide)

end Erdos1160

/-- info: 'Erdos1160.cumulative_twelve_lt_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_lt_proved
