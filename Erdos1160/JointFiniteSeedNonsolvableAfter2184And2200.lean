module

public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders
public import Erdos1160.Order2184NonsolvableCount
public import Erdos1160.Order2200Solvable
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
# The nonsolvable exponent-twelve subtotal after orders 2184 and 2200
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem nonsolvable_pair_subset : ({2184, 2200} : Finset ℕ) ⊆ finiteSeedTwelveAfterTwiceSixtyPrimeOrders := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl
  all_goals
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

/-- The orders remaining in the nonsolvable subtotal after removing orders 2184 and 2200. -/
noncomputable def finiteSeedTwelveNonsolvableAfter2184And2200Orders : Finset ℕ :=
  finiteSeedTwelveAfterTwiceSixtyPrimeOrders \ {2184, 2200}

private theorem nonsolvable_sum_le_of_pair (s : Finset ℕ) (hs : ({2184, 2200} : Finset ℕ) ⊆ s)
    (h : (∑ n ∈ s \ {2184, 2200}, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487844979321) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487884932697 := by
  rw [← sum_sdiff hs]
  have hp : (∑ n ∈ ({2184, 2200} : Finset ℕ), gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 39953376 := by
    simpa [gWith_order2200_nonsolvable_eq_zero] using gWith_order2184_nonsolvable_le
  exact (Nat.add_le_add h hp).trans_eq (by decide)

/-- The remaining 34 nonsolvable rows supply the full nonsolvable subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_orders2184_and_2200
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2184And2200Orders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180487844979321) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188449180487884932697 :=
  nonsolvable_sum_le_of_pair _ nonsolvable_pair_subset h

end Erdos1160
