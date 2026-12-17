module

public import Erdos1160.JointFiniteSeedAfterTransferOrders
public import Erdos1160.CumulativeTwelveSimpleDivisorCounts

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

/-!
# The exponent-twelve subtotal after nine simple-divisor counts
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem simpleDivisorOrders_subset : cumulativeTwelveSimpleDivisorOrders ⊆ finiteSeedTwelveAfterTransferOrders := by
  intro n hn
  simp only [cumulativeTwelveSimpleDivisorOrders, List.mem_toFinset, List.mem_cons,
    List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨?_, by decide +kernel⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide, ?_⟩, by decide +kernel⟩,
      by decide +kernel⟩
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The upper-half orders remaining after the nine simple-divisor counts. -/
noncomputable def finiteSeedTwelveAfterSimpleDivisorOrders : Finset ℕ :=
  finiteSeedTwelveAfterTransferOrders \ cumulativeTwelveSimpleDivisorOrders

private theorem sum_le_after_simple_divisor_orders (s : Finset ℕ) (hs : cumulativeTwelveSimpleDivisorOrders ⊆ s)
    (h : ∑ n ∈ s \ cumulativeTwelveSimpleDivisorOrders, g n ≤ 206578847862302808491) :
    ∑ n ∈ s, g n ≤ 206578855499966877470 := by
  rw [← sum_sdiff hs]
  exact (Nat.add_le_add h cumulative_twelve_simple_divisor_subtotal_le).trans_eq (by decide)

/-- A bound on the remaining subtotal supplies the preceding upper-half premise. -/
theorem finiteSeedTwelve_sum_le_of_simple_divisor_orders
    (h : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491) :
    ∑ n ∈ finiteSeedTwelveAfterTransferOrders, g n ≤ 206578855499966877470 :=
  sum_le_after_simple_divisor_orders finiteSeedTwelveAfterTransferOrders simpleDivisorOrders_subset h

/-- The remaining 47 orders and the order-1024 rank-two center-eight residual
suffice for the comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_rankTwoCenterEight_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h1024 : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 14607018445690806) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_transfer_orders_and_rankTwoCenterEight_residual
    (finiteSeedTwelve_sum_le_of_simple_divisor_orders h12) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_simple_divisor_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_simple_divisor_orders

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankTwoCenterEight_residual'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankTwoCenterEight_residual
