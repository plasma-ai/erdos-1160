module

public import Erdos1160.Order3840MixedCoreCount
public import Erdos1160.Order3840NormalSylows
public import Erdos1160.Order3840Nonsolvable

/-!
# Counting groups of order 3840
-/

@[expose] public section

namespace Erdos1160

/-- The Sylow and binary core counts fit the order-3840 allowance. -/
theorem g_order3840_le : g 3840 ≤ 7014273153336432767 :=
  g_order3840_le_of_sylow_counts (gWith_order3840_normal_odd_prime_le.trans (by decide))
    gWith_order3840_normal_two_le (gWith_order3840_nonsolvable_le.trans (by decide))
    gWith_order3840_mixed_core_one_le gWith_order3840_mixed_core_two_le
    gWith_order3840_mixed_core_three_le

end Erdos1160

/-- info: 'Erdos1160.g_order3840_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3840_le
