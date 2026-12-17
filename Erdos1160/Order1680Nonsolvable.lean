module

public import Erdos1160.Order1680NonsolvableCount
public import Erdos1160.Order1680RadicalFree

/-!
# The nonsolvable count at order 1680
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 32,563,787,904 nonsolvable isomorphism classes of groups
of order 1680. -/
theorem gWith_nonsolvable_order1680_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1680 ≤ 32563787904 :=
  gWith_nonsolvable_order1680_le_of_terminal order1680_radical_free_terminal_orders

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_order1680_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1680_le
