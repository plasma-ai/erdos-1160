module

public import Erdos1160.SmallProperSylowFiveSquare

/-!
# The simple-group obstruction at order 2100
-/

@[expose] public section

namespace Erdos1160

/-- A group of order 2100 cannot be simple. -/
theorem not_isSimpleGroup_of_card_order2100 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2100) : ¬ IsSimpleGroup G :=
  not_isSimpleGroup_of_sylow_five_square (m := 84) (k := 7) hG (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Erdos1160
