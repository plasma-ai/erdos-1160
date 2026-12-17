module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2352And3000
public import Erdos1160.Order2448NonsolvableCount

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
# The nonsolvable exponent-twelve subtotal after order 2448
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem order2448_mem_nonsolvableResidual : 2448 ∈ finiteSeedTwelveNonsolvableAfter2352And3000Orders := by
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

/-- The orders remaining in the nonsolvable subtotal after removing order 2448. -/
noncomputable def finiteSeedTwelveNonsolvableAfter2448Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2352And3000Orders.erase 2448

private theorem nonsolvable_sum_le_of_erase (s : Finset ℕ) (hs : 2448 ∈ s)
    (h : (∑ n ∈ s.erase 2448, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180195601324897) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180200930381793 := by
  rw [← sum_erase_add s _ hs]
  exact (Nat.add_le_add h gWith_order2448_nonsolvable_le).trans_eq (by decide)

/-- The remaining 30 nonsolvable rows supply the full nonsolvable subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_order2448
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2448Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180195601324897) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2352And3000Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180200930381793 :=
  nonsolvable_sum_le_of_erase _ order2448_mem_nonsolvableResidual h

end Erdos1160
