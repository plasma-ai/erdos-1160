module

public import Erdos1160.JointFiniteSeedAfter3968
public import Erdos1160.CumulativeTwelveSolvableOrders

import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.CumulativeTwelveSolvableOrders
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfter3968
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfterTwiceOdd

/-!
# The exponent-twelve seed after counting twelve solvable orders
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem solvableOrders_subset : cumulativeTwelveSolvableOrders ⊆ finiteSeedTwelveAfter3968Orders := by
  intro n hn
  have h : n ∈ ({2205, 2475, 2592, 2744, 2916, 3136, 3159, 3465, 3675, 3888, 4000, 4095} : Finset ℕ) := by
    have heq : cumulativeTwelveSolvableOrders =
        {2205, 2475, 2592, 2744, 2916, 3136, 3159, 3465, 3675, 3888, 4000, 4095} := by decide +kernel
    exact heq ▸ hn
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The upper-half orders remaining after the twelve solvable orders are counted. -/
noncomputable def finiteSeedTwelveAfterSolvableOrders : Finset ℕ :=
  finiteSeedTwelveAfter3968Orders \ cumulativeTwelveSolvableOrders

private theorem sum_le_after_solvable_orders (s : Finset ℕ) (hs : cumulativeTwelveSolvableOrders ⊆ s)
    (hle : ∑ n ∈ s \ cumulativeTwelveSolvableOrders, g n ≤ 206578855639330634353) :
    ∑ n ∈ s, g n ≤ 209206709638246627655 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add hle cumulative_twelve_solvable_subtotal_le).trans_eq (by decide)

/-- The remaining upper-half subtotal and the order-1024 residual suffice
for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_solvable_orders_and_small_center_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSolvableOrders, g n ≤ 206578855639330634353)
    (h1024 : gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822) :
    FiniteCumulative 13 := by
  exact finiteCumulative_thirteen_of_orders2688_3200_3968_and_small_center_residual
    (sum_le_after_solvable_orders finiteSeedTwelveAfter3968Orders solvableOrders_subset h12) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_solvable_orders_and_small_center_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_solvable_orders_and_small_center_residual
