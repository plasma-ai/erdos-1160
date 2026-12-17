module

public import Erdos1160.JointFiniteSeedAfterSylowKernelOrders
public import Erdos1160.CumulativeTwelveSmallSylowImageOrders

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
import all Erdos1160.JointFiniteSeedAfterSylowKernelOrders

/-!
# The exponent-twelve subtotal after the small Sylow action images
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem smallSylowImageOrders_subset : cumulativeTwelveSmallSylowImageOrders ⊆ finiteSeedTwelveAfterSylowKernelOrders := by
  intro n hn
  simp only [cumulativeTwelveSmallSylowImageOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The upper-half orders left after the small Sylow image counts. -/
noncomputable def finiteSeedTwelveAfterSmallSylowImageOrders : Finset ℕ :=
  finiteSeedTwelveAfterSylowKernelOrders \ cumulativeTwelveSmallSylowImageOrders

private theorem sum_le_after_small_sylow_image_orders (s : Finset ℕ) (hs : cumulativeTwelveSmallSylowImageOrders ⊆ s)
    (h : ∑ n ∈ s \ cumulativeTwelveSmallSylowImageOrders, g n ≤ 206578847810818499511) :
    ∑ n ∈ s, g n ≤ 206578847862261327479 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add h cumulative_twelve_small_sylow_image_subtotal_le).trans_eq (by decide)

/-- Bounding the remaining 38 orders supplies the preceding 43-order premise. -/
theorem finiteSeedTwelve_sum_le_of_small_sylow_image_orders
    (h : ∑ n ∈ finiteSeedTwelveAfterSmallSylowImageOrders, g n ≤ 206578847810818499511) :
    ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479 :=
  sum_le_after_small_sylow_image_orders finiteSeedTwelveAfterSylowKernelOrders smallSylowImageOrders_subset h

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_small_sylow_image_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_small_sylow_image_orders
