module

public import Erdos1160.Order128AdaptiveGap
public import Erdos1160.StrictSevenUpperBound

@[expose] public section

open Finset

namespace Erdos1160

/-- The strict cumulative comparison at exponent seven. -/
theorem cumulative_seven_proved :
    ∑ n ∈ Ico 1 (2 ^ 7), g n < g (2 ^ 7) :=
  cumulative_seven_of_gap_lower fourteen_hundred_fourteen_le_dyadic_gap_seven

end Erdos1160

/-- info: 'Erdos1160.cumulative_seven_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_seven_proved
