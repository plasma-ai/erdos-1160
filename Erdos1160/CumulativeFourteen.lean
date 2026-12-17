module

public import Erdos1160.CumulativeFourteenAfterSylowCounts
public import Erdos1160.Order12960Nonsolvable

/-!
# The strict cumulative comparison through exponent fourteen
-/

public section

open Finset

namespace Erdos1160

/-- The last nonsolvable count completes the finite comparison through fourteen. -/
theorem finiteCumulative_fifteen : FiniteCumulative 15 := by
  have h12960 := SeedFourteen.nonsolvable_order12960_le
  apply SeedFourteen.finiteCumulative_fifteen_of_remaining_catalogue
  have hN : SeedFourteen.remainingCatalogueNonsolvableOrders = {12960} := by decide +kernel
  have hS : SeedFourteen.remainingCatalogueSimpleOrders = ∅ := by decide +kernel
  rw [hN, hS, sum_singleton, sum_empty, add_zero]
  exact h12960.trans (by decide +kernel)

/-- The strict cumulative comparison at exponent fourteen. -/
theorem cumulative_fourteen_lt_proved : ∑ n ∈ Ico 1 (2 ^ 14), g n < g (2 ^ 14) :=
  finiteCumulative_fifteen 14 (by decide) (by decide)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_fifteen

/-- info: 'Erdos1160.cumulative_fourteen_lt_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_fourteen_lt_proved
