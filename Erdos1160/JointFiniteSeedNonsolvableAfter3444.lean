module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2448
public import Erdos1160.Order3444Solvable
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
# The nonsolvable exponent-twelve subtotal after order 3444
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem order3444_mem_nonsolvableResidual : 3444 ∈ finiteSeedTwelveNonsolvableAfter2448Orders := by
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

/-- The orders remaining in the nonsolvable subtotal after removing order 3444. -/
noncomputable def finiteSeedTwelveNonsolvableAfter3444Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2448Orders.erase 3444

private theorem nonsolvable_sum_le_of_zero_order3444 (s : Finset ℕ) (hs : 3444 ∈ s)
    (h : (∑ n ∈ s.erase 3444, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180195601324897) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180195601324897 := by
  rw [← sum_erase_add s _ hs]
  simpa only [gWith_order3444_nonsolvable_eq_zero, Nat.add_zero] using h

/-- The remaining 29 nonsolvable rows supply the full nonsolvable subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_order3444
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter3444Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180195601324897) :
    (∑ n ∈ finiteSeedTwelveNonsolvableAfter2448Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180195601324897 :=
  nonsolvable_sum_le_of_zero_order3444 _ order3444_mem_nonsolvableResidual h

end Erdos1160
