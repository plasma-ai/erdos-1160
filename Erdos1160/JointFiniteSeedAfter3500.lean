module

public import Erdos1160.JointFiniteSeedAfterTwiceOdd

import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfterTwiceOdd
import Erdos1160.Order2187Count
import Erdos1160.Order2560Count
import Erdos1160.Order3500Count

/-!
# The exponent-twelve seed after counting groups of orders 2187, 2560 and 3500
-/

public section

open Finset

namespace Erdos1160

private def countedOrders : Finset ℕ := {2187, 2560, 3500}

set_option maxRecDepth 10000 in
private theorem countedOrders_subset : countedOrders ⊆ finiteSeedTwelveAfterTwiceOddOrders := by
  intro n hn
  have h : n = 2187 ∨ n = 2560 ∨ n = 3500 := by simpa [countedOrders] using hn
  rcases h with rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem countedOrders_sum_le : ∑ n ∈ countedOrders, g n ≤ 840643643896175289 := by
  calc
    _ = g 2187 + (g 2560 + g 3500) := by simp [countedOrders]
    _ ≤ _ := (Nat.add_le_add g_order2187_le (Nat.add_le_add order2560_le g_order3500_le)).trans_eq
      (by decide)

/-- The upper-half orders remaining after the counts at 2187, 2560 and 3500. -/
noncomputable def finiteSeedTwelveAfter3500Orders : Finset ℕ :=
  finiteSeedTwelveAfterTwiceOddOrders \ countedOrders

private theorem sum_le_of_remaining_orders (s : Finset ℕ) (hs : countedOrders ⊆ s)
    (hle : ∑ n ∈ s \ countedOrders, g n ≤ 274022099872027560112) :
    ∑ n ∈ s, g n ≤ 274862743515923735401 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add hle countedOrders_sum_le).trans_eq (by decide)

/-- The remaining upper-half subtotal and the order-1024 residual suffice
for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_orders2187_2560_3500_and_small_center_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3500Orders, g n ≤ 274022099872027560112)
    (h1024 : gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822) :
    FiniteCumulative 13 := by
  exact finiteCumulative_thirteen_of_twice_odd_and_small_center_residual
    (sum_le_of_remaining_orders finiteSeedTwelveAfterTwiceOddOrders countedOrders_subset h12) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_orders2187_2560_3500_and_small_center_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_orders2187_2560_3500_and_small_center_residual
