module

public import Erdos1160.CumulativeTenUpperHalfResidual
import Erdos1160.OrderFiveHundredSeventySix
import Erdos1160.OrderSevenHundredTwo
import Erdos1160.Order640Count
import Erdos1160.Order896Count
import Erdos1160.TwiceOddPrimePowerSplitCounts

/-!
# Additional bounds for the exponent-ten upper half
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The remaining upper-half orders after the additional counts. -/
def cumulativeTenOutstandingOrders : Finset ℕ :=
  cumulativeTenUpperHalfReducedOrders \ {576, 640, 702, 750, 810, 896}

/-- The verified bounds leave 21 orders in the upper-half exceptions. -/
theorem cumulative_ten_upper_half_residual_le_of_checked_counts :
    (∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n) ≤
      5326849719 + ∑ n ∈ cumulativeTenOutstandingOrders, g n := by
  let R : Finset ℕ := {576, 640, 702, 750, 810, 896}
  have hknown : (∑ n ∈ R, g n) ≤ 2325372174 := by
    unfold R
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h576 := g_order576_le
    have h640 := order640_le
    have h702 := g_seven_hundred_two_le
    have h750 := g_seven_hundred_fifty_le
    have h810 := g_eight_hundred_ten_le
    have h896 := order896_le
    omega
  have hsub : R ⊆ cumulativeTenUpperHalfReducedOrders := by decide +kernel
  have hsplit : (∑ n ∈ cumulativeTenOutstandingOrders, g n) +
      (∑ n ∈ R, g n) = ∑ n ∈ cumulativeTenUpperHalfReducedOrders, g n :=
    sum_sdiff hsub
  have hbase := cumulative_ten_upper_half_residual_le_inner_actions
  omega

end Erdos1160

/-- info: 'Erdos1160.cumulative_ten_upper_half_residual_le_of_checked_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_upper_half_residual_le_of_checked_counts
