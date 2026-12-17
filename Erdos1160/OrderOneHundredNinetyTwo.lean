module

public import Erdos1160.OrderOneHundredNinetyTwoDihedral
public import Erdos1160.OrderOneHundredNinetyTwoMixedCount
public import Erdos1160.OrderSixtyFourLowRank

/-!
# A group count at order 192

The normal Sylow families use the checked order-64 rank bounds. The
remaining groups have either a symmetric-four or a dihedral quotient.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 20940 isomorphism classes of groups of order 192. -/
theorem g_one_hundred_ninety_two_le : g 192 ≤ 20940 := by
  obtain ⟨h2, h3, h4⟩ := order_sixty_four_middle_rank_caps
  exact g_one_hundred_ninety_two_le_of_rank_and_fixed_rotation h2 h3 h4
    gWith_order_one_hundred_ninety_two_dihedral_le

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_ninety_two_le

end Erdos1160
