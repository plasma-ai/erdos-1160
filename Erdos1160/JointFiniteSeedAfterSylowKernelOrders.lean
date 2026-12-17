module

public import Erdos1160.JointFiniteSeedAfterSimpleDivisorOrders
public import Erdos1160.CumulativeTwelveSylowKernelOrders

import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.CumulativeTwelveSolvableOrders
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfter3968
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfterTwiceOdd

import all Erdos1160.JointFiniteSeedAfterSolvableOrders

import all Erdos1160.JointFiniteSeedAfterTransferOrders
import all Erdos1160.JointFiniteSeedAfterSimpleDivisorOrders

/-!
# The exponent-twelve subtotal after four Sylow action counts
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem sylowKernelOrders_subset : cumulativeTwelveSylowKernelOrders ⊆ finiteSeedTwelveAfterSimpleDivisorOrders := by
  intro n hn
  simp only [cumulativeTwelveSylowKernelOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The upper-half orders left after the Sylow action counts. -/
noncomputable def finiteSeedTwelveAfterSylowKernelOrders : Finset ℕ :=
  finiteSeedTwelveAfterSimpleDivisorOrders \ cumulativeTwelveSylowKernelOrders

private theorem sum_le_after_sylow_kernel_orders (s : Finset ℕ) (hs : cumulativeTwelveSylowKernelOrders ⊆ s)
    (h : ∑ n ∈ s \ cumulativeTwelveSylowKernelOrders, g n ≤ 206578847862261327479) :
    ∑ n ∈ s, g n ≤ 206578847862302808491 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add h cumulative_twelve_sylow_kernel_subtotal_le).trans_eq (by decide)

/-- Bounding the remaining 43 orders supplies the preceding 47-order premise. -/
theorem finiteSeedTwelve_sum_le_of_sylow_kernel_orders
    (h : ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479) :
    ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491 :=
  sum_le_after_sylow_kernel_orders finiteSeedTwelveAfterSimpleDivisorOrders sylowKernelOrders_subset h

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_sylow_kernel_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_sylow_kernel_orders
