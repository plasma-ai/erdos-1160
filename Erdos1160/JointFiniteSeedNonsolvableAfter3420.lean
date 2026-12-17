module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3444
public import Erdos1160.Order3420NonsolvableCount

import all Erdos1160.JointFiniteSeedNonsolvableAfter3444
import all Erdos1160.JointFiniteSeedNonsolvableAfter2448
import all Erdos1160.JointFiniteSeedNonsolvableAfter2976
import all Erdos1160.JointFiniteSeedNonsolvableAfter2184And2200
import all Erdos1160.JointFiniteSeedNonsolvableAfter2352And3000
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
# The nonsolvable exponent-twelve subtotal after order 3420
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem order3420_mem_nonsolvableResidual : 3420 ∈ finiteSeedTwelveNonsolvableAfter3444Orders := by
  refine mem_erase.mpr ⟨by decide, ?_⟩
  refine mem_erase.mpr ⟨by decide, ?_⟩
  refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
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

/-- The nonsolvable orders remaining after counting the order-3420 classes. -/
noncomputable def finiteSeedTwelveNonsolvableAfter3420Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3444Orders.erase 3420

private theorem nonsolvable_sum_le_of_add_order3420 (s : Finset ℕ) (hs : 3420 ∈ s)
    (h : (∑ n ∈ s.erase 3420, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180195601324897 := by
  rw [← sum_erase_add s _ hs]
  exact (Nat.add_le_add h gWith_order3420_nonsolvable_le).trans_eq (by decide)

/-- The remaining 28 nonsolvable rows suffice for the original order subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_order3420
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3420Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487884932697 :=
  finiteSeedTwelve_nonsolvable_sum_le_after_orders2352_and_3000
    (finiteSeedTwelve_nonsolvable_sum_le_after_order2448
      (finiteSeedTwelve_nonsolvable_sum_le_after_order3444
        (nonsolvable_sum_le_of_add_order3420 _ order3420_mem_nonsolvableResidual h)))

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_order3420' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_order3420
