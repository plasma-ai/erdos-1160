module

public import Erdos1160.HigmanFourThreeBurnsideUpper
public import Erdos1160.OrderOneTwentyEightThreeFourUpper
public import Erdos1160.OrderTwoFiftySixGapFromTwoBurnsideCounts

/-!
# The order-256 dyadic gap of 28,193

The two quadratic Burnside lower bounds lose at most 665 and 15 doubled
classes. The retained classes in the other dimensions are disjoint.
-/

@[expose] public section

namespace Erdos1160.Higman

/-- At least 28,193 groups of order 256 are outside the doubling image. -/
theorem order256_dyadic_gap_ge_28193 : 28193 ≤ g 256 - g 128 :=
  order256_gap_lower_of_two_order128_higman_caps
    order128_higman_four_three_classes_le order128_higman_three_four_classes_upper

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order256_dyadic_gap_ge_28193' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order256_dyadic_gap_ge_28193
