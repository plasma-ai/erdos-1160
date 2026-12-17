module

public import Erdos1160.JointFiniteSeedAfterSolvableOrdersRankTwoCenterEight
public import Erdos1160.CumulativeTwelveTransferOrders

import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.CumulativeTwelveSolvableOrders
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfter3968
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfterTwiceOdd

import all Erdos1160.JointFiniteSeedAfterSolvableOrders

/-!
# The exponent-twelve subtotal after seven Sylow transfer orders
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem transferOrders_subset : cumulativeTwelveTransferOrders ⊆ finiteSeedTwelveAfterSolvableOrders := by
  intro n hn
  simp only [cumulativeTwelveTransferOrders, List.mem_toFinset, List.mem_cons,
    List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The upper-half orders remaining after the seven transfer orders are counted. -/
noncomputable def finiteSeedTwelveAfterTransferOrders : Finset ℕ :=
  finiteSeedTwelveAfterSolvableOrders \ cumulativeTwelveTransferOrders

private theorem sum_le_after_transfer_orders (s : Finset ℕ) (hs : cumulativeTwelveTransferOrders ⊆ s)
    (h : ∑ n ∈ s \ cumulativeTwelveTransferOrders, g n ≤ 206578855499966877470) :
    ∑ n ∈ s, g n ≤ 206578855639330634353 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add h cumulative_twelve_transfer_subtotal_le).trans_eq (by decide)

/-- A bound on the remaining subtotal supplies the previous upper-half premise. -/
theorem finiteSeedTwelve_sum_le_of_transfer_orders
    (h : ∑ n ∈ finiteSeedTwelveAfterTransferOrders, g n ≤ 206578855499966877470) :
    ∑ n ∈ finiteSeedTwelveAfterSolvableOrders, g n ≤ 206578855639330634353 := by
  exact sum_le_after_transfer_orders finiteSeedTwelveAfterSolvableOrders transferOrders_subset h

/-- The remaining 56 orders and the narrower order-1024 classes suffice
for the comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_transfer_orders_and_rankTwoCenterEight_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTransferOrders, g n ≤ 206578855499966877470)
    (h1024 : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 14607018445690806) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_solvable_orders_and_rankTwoCenterEight_residual
    (finiteSeedTwelve_sum_le_of_transfer_orders h12) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_transfer_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_transfer_orders
