module

public import Erdos1160.CumulativeTenResidualBudget

import Erdos1160.CumulativeNineGroupCounts
import Erdos1160.Order256RankBudget
import Erdos1160.Order660Count
import Erdos1160.Order672Count
import Erdos1160.Order768ReducedNormalTwo
import Erdos1160.Order792Count
import Erdos1160.Order840Count
import Erdos1160.Order864TightCount
import Erdos1160.Order960Count
import Erdos1160.Order972Count
import Erdos1160.OrderEightHundred
import Erdos1160.OrderFiveHundredForty
import Erdos1160.OrderFiveHundredSixty
import Erdos1160.OrderFiveHundredTwentyEightSharp
import Erdos1160.OrderNineHundred
import Erdos1160.OrderSevenHundredEightyFour
import Erdos1160.OrderSevenHundredFiftySix
import Erdos1160.OrderSevenHundredSixty
import Erdos1160.OrderSixHundred
import Erdos1160.OrderSixHundredFortyEight
import Erdos1160.OrderSixHundredTwelve

/-!
# The remaining orders in the exponent-ten comparison
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The additional verified upper-half orders. -/
def cumulativeTenNewlyCountedOrders : Finset ℕ := {528, 540, 560, 600, 612, 648, 660, 672, 756, 760, 768, 784, 792, 800, 840, 864, 900, 960, 972}

/-- The upper-half orders still needed for strict comparison at exponent ten. -/
def cumulativeTenRemainingOrders : Finset ℕ :=
  cumulativeTenOutstandingOrders \ cumulativeTenNewlyCountedOrders

private theorem newly_counted_orders_le :
    ∑ n ∈ cumulativeTenNewlyCountedOrders, g n ≤ 37794341248 := by
  unfold cumulativeTenNewlyCountedOrders
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h528 := g_five_hundred_twenty_eight_le_756
  have h540 := g_five_hundred_forty_le
  have h560 := g_five_hundred_sixty_le
  have h600 := g_six_hundred_le
  have h612 := g_six_hundred_twelve_le
  have h648 := g_six_hundred_forty_eight_le
  have h660 := order660_le
  have h672 := g_order672_le
  have h756 := g_seven_hundred_fifty_six_le
  have h760 := g_seven_hundred_sixty_le
  have h768 := g_order768_le_reduced
  have h784 := g_seven_hundred_eighty_four_le
  have h792 := order792_le
  have h800 := g_eight_hundred_le_21781184
  have h840 := order840_le
  have h864 := order864_le_96252704
  have h900 := g_nine_hundred_le
  have h960 := order960_le
  have h972 := g_order972_le
  omega

/-- The subtotal at the two remaining orders suffices for the exponent-ten allowance. -/
theorem cumulativeWithoutPredecessor_ten_le_of_two_remaining
    (h : ∑ n ∈ cumulativeTenRemainingOrders, g n ≤ 2481934802) :
    cumulativeWithoutPredecessor 10 ≤ 47595033716 := by
  apply cumulativeWithoutPredecessor_ten_le_of_residual_budget
  let lower := cumulativeWithoutPredecessor 9 + g 256
  have hsub : cumulativeTenNewlyCountedOrders ⊆ cumulativeTenOutstandingOrders := by decide +kernel
  have hsplit : (∑ n ∈ cumulativeTenRemainingOrders, g n) +
      (∑ n ∈ cumulativeTenNewlyCountedOrders, g n) = ∑ n ∈ cumulativeTenOutstandingOrders, g n :=
    sum_sdiff hsub
  have hlower : lower ≤ 1974533365 :=
    Nat.add_le_add cumulative_nine_without_predecessor_le_8232168 order256_count_le_1966301197
  calc
    _ = lower + ((∑ n ∈ cumulativeTenRemainingOrders, g n) +
          ∑ n ∈ cumulativeTenNewlyCountedOrders, g n) := congrArg (lower + ·) hsplit.symm
    _ ≤ 1974533365 + (2481934802 + 37794341248) :=
      Nat.add_le_add hlower (Nat.add_le_add h newly_counted_orders_le)
    _ = _ := by decide

end Erdos1160

/-- info: 'Erdos1160.cumulativeWithoutPredecessor_ten_le_of_two_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulativeWithoutPredecessor_ten_le_of_two_remaining
