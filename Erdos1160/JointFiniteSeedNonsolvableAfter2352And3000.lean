module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2976
public import Erdos1160.Order2352And3000Count

import all Erdos1160.JointFiniteSeedNonsolvableAfter2976
import all Erdos1160.JointFiniteSeedNonsolvableAfter2184And2200
import all Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders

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
# The nonsolvable exponent-twelve subtotal after orders 2352 and 3000
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem orders2352_and_3000_subset : ({2352, 3000} : Finset ℕ) ⊆
    finiteSeedTwelveNonsolvableAfter2976Orders := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl
  all_goals
    refine mem_erase.mpr ⟨by decide, ?_⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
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

/-- The nonsolvable subtotal after removing orders 2352 and 3000 from the order-2976 residual. -/
noncomputable def finiteSeedTwelveNonsolvableAfter2352And3000Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2976Orders \ {2352, 3000}

private theorem nonsolvable_sum_le_of_orders2352_and_3000 (s : Finset ℕ)
    (hs : ({2352, 3000} : Finset ℕ) ⊆ s)
    (h : (∑ n ∈ s \ {2352, 3000}, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180200930381793) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180202142297721 := by
  rw [← sum_sdiff hs]
  have hp : (∑ n ∈ ({2352, 3000} : Finset ℕ), gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1211915928 := by
    simpa using Nat.add_le_add gWith_order2352_nonsolvable_le gWith_order3000_nonsolvable_le
  exact (Nat.add_le_add h hp).trans_eq (by decide)

/-- The 31 residual rows suffice for the nonsolvable subtotal on the original 36 orders. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_orders2352_and_3000
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2352And3000Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180200930381793) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487884932697 :=
  finiteSeedTwelve_nonsolvable_sum_le_after_orders2184_and_2200
    (finiteSeedTwelve_nonsolvable_sum_le_after_order2976
      (nonsolvable_sum_le_of_orders2352_and_3000 finiteSeedTwelveNonsolvableAfter2976Orders
        orders2352_and_3000_subset h))

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_orders2352_and_3000' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_orders2352_and_3000
