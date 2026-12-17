module

public import Erdos1160.Order2640SmallSylowImage

/-!
# The subtotal from small Sylow action images
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Upper-half orders whose Sylow action images give small normal kernels. -/
def cumulativeTwelveSmallSylowImageOrders : Finset ℕ := {2640, 3040, 3276, 3672, 3800}

/-- The five group counts give a subtotal of at most 51,442,827,968 classes. -/
theorem cumulative_twelve_small_sylow_image_subtotal_le :
    ∑ n ∈ cumulativeTwelveSmallSylowImageOrders, g n ≤ 51442827968 := by
  simpa [cumulativeTwelveSmallSylowImageOrders] using
    Nat.add_le_add g_order2640_le
      (Nat.add_le_add g_order3040_le (Nat.add_le_add g_order3276_le (Nat.add_le_add g_order3672_le g_order3800_le)))

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_small_sylow_image_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_small_sylow_image_subtotal_le
