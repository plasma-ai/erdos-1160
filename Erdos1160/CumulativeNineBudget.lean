module

public import Erdos1160.CumulativeEightBudget
public import Erdos1160.CumulativeNineOrdinaryCounts
public import Erdos1160.EarlyCumulativeBudgets

import Erdos1160.FiniteOddPrimePowerSplitCounts
import Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFiveHundredSharp
import Erdos1160.OrderFourHundredFifty
import Erdos1160.OrderFourHundredFortyEightSharp
import Erdos1160.OrderFourHundredNinetyFive
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderOneFortySevenSharp
import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderOneHundredNinetyTwo
import Erdos1160.OrderOneHundredSixty
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneHundredSixtyTwo
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderThreeHundredFifteen
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.OrderThreeHundredNinetySix
import Erdos1160.OrderThreeHundredTwentySharp
import Erdos1160.OrderTwoHundred
import Erdos1160.OrderTwoHundredEighty
import Erdos1160.OrderTwoHundredFifty
import Erdos1160.OrderTwoHundredForty
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.OrderTwoHundredSixteen
import Erdos1160.OrderTwoHundredSixtyFour
import Erdos1160.OrderTwoHundredTen
import Erdos1160.OrderTwoHundredTwentyFour
import Erdos1160.OrderTwoNinetyFourCount
import Erdos1160.PrimeSquareProductCounts
import Erdos1160.StrictSevenUpperBound

/-!
# The additive cumulative budget at exponent nine
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The exceptional orders still charged to the strict exponent-nine comparison. -/
noncomputable def cumulativeNineRemainingOrders : Finset ℕ :=
  {270, 288, 300, 306, 324, 336, 350, 360, 384, 392, 400, 432, 480, 486, 504}

private noncomputable def cumulativeNineResolvedOrders : Finset ℕ :=
  {264, 280, 294, 315, 320, 351, 375, 380, 396, 405, 420, 441, 448, 450, 484, 495, 500}

private def eight_exceptional_cap : ℕ → ℕ
  | 132 => 98
  | 144 => 17292
  | 147 => 10
  | 150 => 1924
  | 160 => 5470
  | 162 => 15264
  | 168 => 5512
  | 180 => 201
  | 192 => 20940
  | 196 => 4096
  | 200 => 16384
  | 210 => 360
  | 216 => 14147
  | 224 => 3230
  | 225 => 36
  | 240 => 9157
  | 243 => 16095
  | 250 => 16640
  | 252 => 1800
  | _ => 0

private theorem eight_exceptional_count_le_cap (n : ℕ) (hn : n ∈ pointwiseEightExceptionalOrders) :
    g n ≤ eight_exceptional_cap n := by
  simp only [pointwiseEightExceptionalOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one_hundred_thirty_two_le
  · exact g_one_hundred_forty_four_le
  · exact g_one_hundred_forty_seven_le_ten
  · exact g_one_hundred_fifty_le
  · exact g_one_hundred_sixty_le
  · exact g_one_hundred_sixty_two_le
  · exact g_one_hundred_sixty_eight_le
  · exact g_one_hundred_eighty_le
  · exact g_one_hundred_ninety_two_le
  · exact g_one_hundred_ninety_six_le
  · exact g_two_hundred_le
  · exact g_two_hundred_ten_le
  · exact g_two_hundred_sixteen_le
  · exact g_two_hundred_twenty_four_le
  · exact g_two_hundred_twenty_five_le
  · exact g_two_hundred_forty_le_9157
  · exact g_order243_le
  · exact g_two_hundred_fifty_le
  · exact g_two_hundred_fifty_two_le

private theorem eight_exceptional_subtotal_le :
    ∑ n ∈ pointwiseEightExceptionalOrders, g n ≤ 148656 :=
  (sum_le_sum fun n hn => eight_exceptional_count_le_cap n hn).trans_eq (by decide +kernel)

private def nine_resolved_cap : ℕ → ℕ
  | 264 => 4785
  | 280 => 2850
  | 294 => 640
  | 315 => 810
  | 320 => 83288
  | 351 => 145
  | 375 => 390
  | 380 => 64160
  | 396 => 200
  | 405 => 2310
  | 420 => 1740
  | 441 => 324
  | 448 => 77964
  | 450 => 43200
  | 484 => 1024
  | 495 => 90
  | 500 => 163840
  | _ => 0

private theorem nine_resolved_count_le_cap (n : ℕ) (hn : n ∈ cumulativeNineResolvedOrders) :
    g n ≤ nine_resolved_cap n := by
  simp only [cumulativeNineResolvedOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_two_hundred_sixty_four_le
  · exact g_two_hundred_eighty_le
  · exact g_two_hundred_ninety_four_le_640
  · exact g_three_hundred_fifteen_le
  · exact g_three_hundred_twenty_le_83288
  · exact g_three_hundred_fifty_one_le
  · exact g_three_hundred_seventy_five_le
  · exact g_three_hundred_eighty_le
  · exact g_three_hundred_ninety_six_le
  · exact g_four_hundred_five_le
  · exact g_four_hundred_twenty_le
  · exact g_four_hundred_forty_one_le
  · exact g_four_hundred_forty_eight_le_77964
  · exact g_four_hundred_fifty_le
  · exact g_four_hundred_eighty_four_le
  · exact g_four_hundred_ninety_five_le
  · exact g_five_hundred_le_163840

private theorem nine_resolved_subtotal_le :
    ∑ n ∈ cumulativeNineResolvedOrders, g n ≤ 447760 :=
  (sum_le_sum fun n hn => nine_resolved_count_le_cap n hn).trans_eq (by decide +kernel)

set_option maxRecDepth 4096 in
/-- All orders below 256 contribute at most 317523 classes. -/
theorem cumulative_nine_lower_half_le : ∑ n ∈ Ico 1 256, g n ≤ 317523 := by
  have hsub : pointwiseEightExceptionalOrders ⊆ Ico 129 256 := by decide +kernel
  have hfilter : (Ico 129 256).filter (fun n => ¬ n ∉ pointwiseEightExceptionalOrders) =
      pointwiseEightExceptionalOrders := by
    ext n
    simp only [mem_filter, not_not]
    exact ⟨And.right, fun hn => ⟨hsub hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (Ico 129 256) (fun n => n ∉ pointwiseEightExceptionalOrders) g
  rw [hfilter] at hsplit
  have hordinary := cumulative_eight_ordinary_upper_half_le
  have hexceptional := eight_exceptional_subtotal_le
  have hseven := cumulative_seven_without_predecessor_le_1413
  have h64 := g_sixty_four_le_1068
  have h128 := g_one_hundred_twenty_eight_le
  have hprefix : (∑ n ∈ Ico 1 256, g n) = cumulativeWithoutPredecessor 8 + g 128 :=
    cumulative_eq_without_predecessor_add (m := 8) (by decide)
  have hstep : cumulativeWithoutPredecessor 8 = cumulativeWithoutPredecessor 7 + g 64 +
      ∑ n ∈ Ico 129 256, g n := cumulativeWithoutPredecessor_succ (m := 7) (by decide)
  rw [hprefix, hstep, ← hsplit]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hseven h64)
    (Nat.add_le_add hordinary hexceptional)) h128

set_option maxRecDepth 4096 in
/-- All orders other than 256 and the remaining exceptional orders
contribute at most 908301 classes. -/
theorem cumulative_nine_without_predecessor_le_residual :
    cumulativeWithoutPredecessor 9 ≤ 908301 + ∑ n ∈ cumulativeNineRemainingOrders, g n := by
  have hsub : pointwiseNineExceptionalOrders ⊆ Ico 257 512 := by decide +kernel
  have hfilter : (Ico 257 512).filter (fun n => ¬ n ∉ pointwiseNineExceptionalOrders) =
      pointwiseNineExceptionalOrders := by
    ext n
    simp only [mem_filter, not_not]
    exact ⟨And.right, fun hn => ⟨hsub hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (Ico 257 512) (fun n => n ∉ pointwiseNineExceptionalOrders) g
  have hcover : cumulativeNineResolvedOrders ∪ cumulativeNineRemainingOrders = pointwiseNineExceptionalOrders := by
    decide +kernel
  have hd : Disjoint cumulativeNineResolvedOrders cumulativeNineRemainingOrders := by decide +kernel
  rw [hfilter, ← hcover, sum_union hd] at hsplit
  have hregular := cumulative_nine_ordinary_upper_half_le
  have hresolved := nine_resolved_subtotal_le
  have hlower := cumulative_nine_lower_half_le
  have hstep : cumulativeWithoutPredecessor 9 = cumulativeWithoutPredecessor 8 + g 128 +
      ∑ n ∈ Ico 257 512, g n := cumulativeWithoutPredecessor_succ (m := 8) (by decide)
  have hprefix : (∑ n ∈ Ico 1 256, g n) = cumulativeWithoutPredecessor 8 + g 128 :=
    cumulative_eq_without_predecessor_add (m := 8) (by decide)
  rw [hstep, ← hprefix, ← hsplit]
  calc
    _ ≤ 317523 + (143018 + (447760 + ∑ n ∈ cumulativeNineRemainingOrders, g n)) :=
      Nat.add_le_add hlower (Nat.add_le_add hregular (Nat.add_le_add hresolved le_rfl))
    _ = _ := by omega

/-- The remaining fifteen orders suffice for the strict cumulative comparison. -/
theorem cumulative_nine_of_remaining_budget
    (hbudget : ∑ n ∈ cumulativeNineRemainingOrders, g n ≤ 4808134) :
    ∑ n ∈ Ico 1 (2 ^ 9), g n < g (2 ^ 9) := by
  apply cumulative_of_early_count_bound (by decide) (by decide)
  have h := cumulative_nine_without_predecessor_le_residual
  change cumulativeWithoutPredecessor 9 ≤ 5716435
  omega

end Erdos1160

/--
info: 'Erdos1160.cumulative_nine_of_remaining_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_nine_of_remaining_budget
