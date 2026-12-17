module

public import Erdos1160.CumulativeTenUpperHalf
import Erdos1160.CumulativeTenPrimePowerSplit
import Erdos1160.CumulativeTenPrimeTransfer
import Erdos1160.LargePrimeFullIndexCaps
import Erdos1160.MixedPrimeSquareSylowCounts
import Erdos1160.OrderOneThousand
import Erdos1160.OrderSevenHundredTwentyNine
import Erdos1160.OrderTenTwiceOddNormalPrime

/-!
# Remaining orders in the upper half at exponent ten

The additional transfer and split-action counts bound the listed
orders. The subtotal retains only the orders that still need counts.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders from 513 to 1023 still requiring count estimates in the cumulative comparison. -/
def cumulativeTenUpperHalfReducedOrders : Finset ℕ :=
  {
  528, 540, 560, 576, 600, 612, 640, 648, 660,
  672, 702, 720, 750, 756, 760, 768, 784, 792,
  800, 810, 840, 864, 896, 900, 960, 972, 1008
  }

private def resolvedUpperHalfOrders : Finset ℕ :=
  {
  520, 525, 546, 552, 588, 605, 616, 630, 675,
  676, 686, 700, 726, 728, 729, 735, 858, 870,
  882, 918, 924, 945, 968, 980, 990, 992, 1000,
  1014
  }

private def resolvedUpperHalfCap : ℕ → ℕ
  | 520 => 5760
  | 525 => 44825
  | 546 => 72
  | 552 => 1551
  | 588 => 28901376
  | 605 => 50
  | 616 => 8055350
  | 630 => 180
  | 675 => 270
  | 676 => 4096
  | 686 => 22400
  | 700 => 16384
  | 726 => 844800
  | 728 => 6960
  | 729 => 2951623314
  | 735 => 25480
  | 858 => 72
  | 870 => 8
  | 882 => 1632960
  | 918 => 60
  | 924 => 19992
  | 945 => 43740
  | 968 => 40960
  | 980 => 16384
  | 990 => 100
  | 992 => 5985
  | 1000 => 6809792
  | 1014 => 3354624
  | _ => 0

private theorem resolved_upper_half_cap (n : ℕ) (hn : n ∈ resolvedUpperHalfOrders) :
    g n ≤ resolvedUpperHalfCap n := by
  simp only [resolvedUpperHalfOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_five_hundred_twenty_le
  · exact g_five_hundred_twenty_five_le
  · exact g_five_hundred_forty_six_le
  · exact g_five_hundred_fifty_two_le
  · exact g_five_hundred_eighty_eight_le
  · exact g_six_hundred_five_le
  · exact g_six_hundred_sixteen_le
  · exact g_six_hundred_thirty_le
  · exact g_six_hundred_seventy_five_le
  · exact g_six_hundred_seventy_six_le
  · exact g_six_hundred_eighty_six_le
  · exact g_seven_hundred_le
  · exact g_seven_hundred_twenty_six_le
  · exact g_seven_hundred_twenty_eight_le
  · exact g_seven_hundred_twenty_nine_le_inner_actions
  · exact g_seven_hundred_thirty_five_le
  · exact g_eight_hundred_fifty_eight_le
  · exact g_eight_hundred_seventy_le
  · exact g_eight_hundred_eighty_two_le
  · exact g_nine_hundred_eighteen_le
  · exact g_nine_hundred_twenty_four_le
  · exact g_nine_hundred_forty_five_le
  · exact g_nine_hundred_sixty_eight_le
  · exact g_nine_hundred_eighty_le
  · exact g_nine_hundred_ninety_le
  · exact g_nine_hundred_ninety_two_le
  · exact g_one_thousand_le_6809792
  · exact g_one_thousand_fourteen_le

private theorem resolved_upper_half_sum_le :
    (∑ n ∈ resolvedUpperHalfOrders, g n) ≤ 3001477545 :=
  (sum_le_sum fun n hn => resolved_upper_half_cap n hn).trans_eq (by decide +kernel)

/-- The verified count bounds leave 27 orders from the initial residual set. -/
theorem cumulative_ten_upper_half_residual_le_inner_actions :
    (∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n) ≤
      3001477545 + ∑ n ∈ cumulativeTenUpperHalfReducedOrders, g n := by
  have hcover : resolvedUpperHalfOrders ∪ cumulativeTenUpperHalfReducedOrders =
      cumulativeTenUpperHalfRemainingOrders := by decide +kernel
  have hd : Disjoint resolvedUpperHalfOrders cumulativeTenUpperHalfReducedOrders := by decide +kernel
  rw [← hcover, sum_union hd]
  exact Nat.add_le_add_right resolved_upper_half_sum_le _

/-- The previous allowance for these resolved orders also follows from the sharpened split. -/
theorem cumulative_ten_upper_half_residual_le :
    (∑ n ∈ cumulativeTenUpperHalfRemainingOrders, g n) ≤
      25810925265 + ∑ n ∈ cumulativeTenUpperHalfReducedOrders, g n :=
  cumulative_ten_upper_half_residual_le_inner_actions.trans (Nat.add_le_add_right (by decide) _)

end Erdos1160

/--
info: 'Erdos1160.cumulative_ten_upper_half_residual_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_upper_half_residual_le

/--
info: 'Erdos1160.cumulative_ten_upper_half_residual_le_inner_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_upper_half_residual_le_inner_actions
