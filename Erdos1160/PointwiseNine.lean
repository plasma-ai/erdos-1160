module

public import Erdos1160.OrderThreeHundredEightyFour
public import Erdos1160.PointwiseNineOfOrderThreeHundredEightyFour

/-!
# The pointwise comparison through exponent nine
-/

@[expose] public section

namespace Erdos1160

/-- The pointwise comparison for all exponents at most nine. -/
theorem pointwise_le_nine
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) :=
  pointwise_le_nine_of_order_three_hundred_eighty_four g_three_hundred_eighty_four_le hn hnm hm

/-- info: 'Erdos1160.pointwise_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine

end Erdos1160
