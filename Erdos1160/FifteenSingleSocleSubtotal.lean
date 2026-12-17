module

public import Erdos1160.FifteenClassSubtotalJoin
public import Erdos1160.FifteenPaidNonsolvableRows

/-! # The exponent-fifteen comparison after three nonsolvable rows -/

public section

open Finset

namespace Erdos1160.FiniteRange

/-- The nonsolvable estimates at orders 21504, 30720 and 32256 pay their single-socle contributions. -/
theorem cumulative_fifteen_lt_of_unpaid_single_socle_subtotal
    (hcount : (∑ n ∈ fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable \
        fifteenPaidNonsolvableOrders, dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) ≤
      38422369760812955181901706144845408621067417638) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_single_socle_subtotal
  exact (sum_single_socle_le_of_fifteenPaidNonsolvableOrders _).trans
    ((Nat.add_le_add_right hcount _).trans_eq (by decide +kernel))

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_unpaid_single_socle_subtotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_unpaid_single_socle_subtotal
