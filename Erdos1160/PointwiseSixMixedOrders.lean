module

public import Erdos1160.OrderFiftyFour
public import Erdos1160.OrderFiftySix
public import Erdos1160.OrderSixty
public import Erdos1160.OrderThirtySix
public import Erdos1160.PointwiseSixArithmetic

/-!
# Reduction of exponent six to orders forty-eight and sixty-four

The mixed orders other than forty-eight have at most fifty isomorphism
classes. A lower bound of fifty at order sixty-four then suffices for
their comparisons.
-/

@[expose] public section

namespace Erdos1160

/-- The comparison through exponent six follows from the order forty-eight
comparison and fifty distinct groups of order sixty-four. -/
theorem pointwise_le_six_of_forty_eight (h64 : 50 ≤ g 64) (h48 : g 48 ≤ g 64)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 6) : g n ≤ g (2 ^ m) :=
  pointwise_le_six_of_mixed_orders h64 g_thirty_six_le_fifty h48
    (g_fifty_four_le_thirty.trans (by decide)) g_fifty_six_le_fifty
    (g_sixty_le_twenty_nine.trans (by decide)) hn hnm hm

/-- info: 'Erdos1160.pointwise_le_six_of_forty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_six_of_forty_eight

end Erdos1160
