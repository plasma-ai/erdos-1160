module

public import Erdos1160.JointFiniteSeedAfterSmallSylowImageOrders
public import Erdos1160.CumulativeTwelveTwiceSixtyPrime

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
import all Erdos1160.JointFiniteSeedAfterSmallSylowImageOrders

/-!
# The exponent-twelve subtotal after the two sign-kernel counts
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem twiceSixtyPrimeOrders_subset : cumulativeTwelveTwiceSixtyPrimeOrders ⊆ finiteSeedTwelveAfterSmallSylowImageOrders := by
  intro n hn
  simp only [cumulativeTwelveTwiceSixtyPrimeOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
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

/-- The upper-half orders left after the two sign-kernel counts. -/
noncomputable def finiteSeedTwelveAfterTwiceSixtyPrimeOrders : Finset ℕ :=
  finiteSeedTwelveAfterSmallSylowImageOrders \ cumulativeTwelveTwiceSixtyPrimeOrders

private theorem sum_le_after_twice_sixty_prime_orders (s : Finset ℕ) (hs : cumulativeTwelveTwiceSixtyPrimeOrders ⊆ s)
    (h : ∑ n ∈ s \ cumulativeTwelveTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367) :
    ∑ n ∈ s, g n ≤ 206578847810818499511 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add h cumulative_twelve_twice_sixty_prime_subtotal_le).trans_eq (by decide)

/-- Bounding the remaining 36 orders supplies the preceding 38-order premise. -/
theorem finiteSeedTwelve_sum_le_of_twice_sixty_prime_orders
    (h : ∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367) :
    ∑ n ∈ finiteSeedTwelveAfterSmallSylowImageOrders, g n ≤ 206578847810818499511 :=
  sum_le_after_twice_sixty_prime_orders finiteSeedTwelveAfterSmallSylowImageOrders twiceSixtyPrimeOrders_subset h

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_twice_sixty_prime_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_twice_sixty_prime_orders
