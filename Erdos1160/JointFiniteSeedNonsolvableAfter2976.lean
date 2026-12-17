module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2184And2200
public import Erdos1160.Order2976NonsolvableCount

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
# The nonsolvable exponent-twelve subtotal after order 2976
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem order2976_mem_nonsolvableResidual : 2976 ∈ finiteSeedTwelveNonsolvableAfter2184And2200Orders := by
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

/-- The orders remaining in the nonsolvable subtotal after removing order 2976. -/
noncomputable def finiteSeedTwelveNonsolvableAfter2976Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2184And2200Orders.erase 2976

private theorem nonsolvable_sum_le_of_erase (s : Finset ℕ) (hs : 2976 ∈ s)
    (h : (∑ n ∈ s.erase 2976, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180202142297721) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487844979321 := by
  rw [← sum_erase_add s _ hs]
  exact (Nat.add_le_add h gWith_order2976_nonsolvable_le).trans_eq (by decide)

/-- The remaining 33 nonsolvable rows supply the full nonsolvable subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_order2976
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2976Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180202142297721) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2184And2200Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180487844979321 :=
  nonsolvable_sum_le_of_erase _ order2976_mem_nonsolvableResidual h

end Erdos1160
