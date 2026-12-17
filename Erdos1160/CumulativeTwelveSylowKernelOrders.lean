module

public import Erdos1160.Order3080Count
public import Erdos1160.SylowKernelNormalPrimeCounts

/-!
# Four upper-half counts from kernels of Sylow actions
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Four residual orders with normal prime subgroups detected by their Sylow actions. -/
def cumulativeTwelveSylowKernelOrders : Finset ℕ := {2760, 3060, 3080, 3864}

/-- The four group orders together contribute at most 41,481,012 isomorphism classes. -/
theorem cumulative_twelve_sylow_kernel_subtotal_le :
    ∑ n ∈ cumulativeTwelveSylowKernelOrders, g n ≤ 41481012 := by
  simpa [cumulativeTwelveSylowKernelOrders] using
    Nat.add_le_add g_order2760_le (Nat.add_le_add g_order3060_le (Nat.add_le_add g_order3080_le g_order3864_le))

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_sylow_kernel_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_sylow_kernel_subtotal_le
