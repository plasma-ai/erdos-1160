module

public import Erdos1160.HigmanClassTwoEffectiveContribution
import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The integer comparison for the next block of class-two exponents. -/
theorem weighted_classTwo_eval_lt_higman_next (a : ℕ) (ha : 13 ≤ a) (hA : a ≤ 24) :
    2 ^ a * centralElementarySquareBoundEval a < higmanLowerBoundEval (a + 2) := by
  interval_cases a <;> decide +kernel

/-- The weighted class-two count stays below the group count two powers later through exponent 24. -/
theorem weighted_central_elementary_square_count_lt_24 (a : ℕ) (ha : 8 ≤ a) (hA : a ≤ 24) :
    2 ^ a * gWith (fun G => HasCentralElementarySquares G) (2 ^ a) < g (2 ^ (a + 2)) := by
  by_cases h : a ≤ 12
  · exact weighted_central_elementary_square_count_lt_small a ha h
  have hc := (central_elementary_square_count_le_split_bound a).trans (class_two_split_bound_le_eval a)
  have hv := weighted_classTwo_eval_lt_higman_next a (by omega) hA
  exact ((Nat.mul_le_mul_left (2 ^ a) hc).trans_lt hv).trans_le (higmanLowerBoundEval_le (a + 2))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_central_elementary_square_count_lt_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_central_elementary_square_count_lt_24
