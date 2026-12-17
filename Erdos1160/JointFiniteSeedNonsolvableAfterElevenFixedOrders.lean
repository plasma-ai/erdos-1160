module

public import Erdos1160.JointFiniteSeedNonsolvableAfter3420
public import Erdos1160.Order2464And3432Solvable

import all Erdos1160.JointFiniteSeedNonsolvableAfter3420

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
# The nonsolvable exponent-twelve subtotal after the two Sylow eleven orders
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem elevenFixedOrders_subset_nonsolvableResidual :
    cumulativeTwelveElevenFixedOrders ⊆ finiteSeedTwelveNonsolvableAfter3420Orders := by
  intro n hn
  simp only [cumulativeTwelveElevenFixedOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl
  all_goals
    refine mem_erase.mpr ⟨by decide, ?_⟩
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

/-- The nonsolvable orders remaining after removing 2464 and 3432. -/
noncomputable def finiteSeedTwelveNonsolvableAfterElevenFixedOrders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter3420Orders \ cumulativeTwelveElevenFixedOrders

private theorem nonsolvable_count_eq_zero_of_elevenFixedOrder {n : ℕ}
    (hn : n ∈ cumulativeTwelveElevenFixedOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder hn G (hG.symm ▸ dvd_rfl))
  simp [gWith, he]

private theorem nonsolvable_sum_le_of_elevenFixedOrders (s : Finset ℕ)
    (hs : cumulativeTwelveElevenFixedOrders ⊆ s)
    (h : (∑ n ∈ s \ cumulativeTwelveElevenFixedOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      188448468820745125661) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hzero : (∑ n ∈ cumulativeTwelveElevenFixedOrders, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hn => nonsolvable_count_eq_zero_of_elevenFixedOrder hn
  rw [← sum_sdiff hs, hzero, Nat.add_zero]
  exact h

/-- The remaining 26 nonsolvable rows suffice for the original order subtotal. -/
theorem finiteSeedTwelve_nonsolvable_sum_le_after_elevenFixedOrders
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfterElevenFixedOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188449180487884932697 :=
  finiteSeedTwelve_nonsolvable_sum_le_after_order3420
    (nonsolvable_sum_le_of_elevenFixedOrders _ elevenFixedOrders_subset_nonsolvableResidual h)

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_elevenFixedOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_nonsolvable_sum_le_after_elevenFixedOrders
