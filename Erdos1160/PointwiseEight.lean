module

public import Erdos1160.OrderOneHundredNinetyTwo
public import Erdos1160.PointwiseEightOfOrderOneHundredNinetyTwo

/-!
# Pointwise comparison through exponent eight

The order-192 count discharges the last finite comparison.
-/

@[expose] public section

namespace Erdos1160

/-- The group count is at most that of the power of two for exponents through eight. -/
theorem pointwise_le_eight {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 8) :
    g n ≤ g (2 ^ m) :=
  pointwise_le_eight_of_order_one_hundred_ninety_two g_one_hundred_ninety_two_le hn hnm hm

/-- info: 'Erdos1160.pointwise_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_eight

end Erdos1160
