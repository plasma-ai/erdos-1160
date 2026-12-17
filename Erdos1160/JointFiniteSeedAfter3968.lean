module

public import Erdos1160.JointFiniteSeedAfter3500

import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfterTwiceOdd
import Erdos1160.Order2688Count
import Erdos1160.Order3200Count
import Erdos1160.Order3968Count

/-!
# The exponent-twelve seed after counting groups of orders 2688, 3200 and 3968
-/

public section

open Finset

namespace Erdos1160

private def furtherOrders : Finset ℕ := {2688, 3200, 3968}

set_option maxRecDepth 10000 in
private theorem furtherOrders_subset : furtherOrders ⊆ finiteSeedTwelveAfter3500Orders := by
  intro n hn
  have h : n = 2688 ∨ n = 3200 ∨ n = 3968 := by simpa [furtherOrders] using hn
  rcases h with rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem furtherOrders_sum_le : ∑ n ∈ furtherOrders, g n ≤ 64815390233780932457 := by
  calc
    _ = g 2688 + (g 3200 + g 3968) := by simp [furtherOrders]
    _ ≤ _ := (Nat.add_le_add order2688_le (Nat.add_le_add g_order3200_le g_order3968_le)).trans_eq
      (by decide)

/-- The upper-half orders remaining after the counts at 2688, 3200 and 3968. -/
noncomputable def finiteSeedTwelveAfter3968Orders : Finset ℕ :=
  finiteSeedTwelveAfter3500Orders \ furtherOrders

private theorem sum_le_after_further_counts (s : Finset ℕ) (hs : furtherOrders ⊆ s)
    (hle : ∑ n ∈ s \ furtherOrders, g n ≤ 209206709638246627655) :
    ∑ n ∈ s, g n ≤ 274022099872027560112 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add hle furtherOrders_sum_le).trans_eq (by decide)

/-- The remaining upper-half subtotal and the order-1024 residual suffice
for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_orders2688_3200_3968_and_small_center_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3968Orders, g n ≤ 209206709638246627655)
    (h1024 : gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822) :
    FiniteCumulative 13 := by
  exact finiteCumulative_thirteen_of_orders2187_2560_3500_and_small_center_residual
    (sum_le_after_further_counts finiteSeedTwelveAfter3500Orders furtherOrders_subset h12) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_orders2688_3200_3968_and_small_center_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_orders2688_3200_3968_and_small_center_residual
