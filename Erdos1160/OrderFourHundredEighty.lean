module

public import Erdos1160.OrderFourHundredEightyNonsolvableCount
public import Erdos1160.OrderFourHundredEightySolvableCount

/-!
# The number of groups of order 480
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 3,535,443 groups of order 480 up to isomorphism. -/
theorem g_four_hundred_eighty_le : g 480 ≤ 3535443 := by
  rw [g_eq_solvable_add_nonsolvable]
  exact Nat.add_le_add solvable_four_hundred_eighty_classes_le
    gWith_order_four_hundred_eighty_nonsolvable_le

end Erdos1160

/-- info: 'Erdos1160.g_four_hundred_eighty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_eighty_le
