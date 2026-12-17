module

public import Erdos1160.CumulativeNineBudget
import all Erdos1160.CumulativeNineBudget
import Erdos1160.OrderFourHundredEightySharp
import Erdos1160.OrderFourHundredEightySixWeightedBound
import Erdos1160.OrderFourHundredSharp
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderThreeHundredNinetyTwoRankBound
import Erdos1160.OrderThreeHundredSharp
import Erdos1160.OrderThreeHundredSixtySharp
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.OrderTwoHundredEightyEightOddKernelSharp
import Erdos1160.TwiceCentralPrimePowerSharp

/-!
# The group counts below order 512
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 4096 in
/-- All orders below 256 contribute at most 226351 classes. -/
private theorem cumulative_nine_lower_half_le_226351 : ∑ n ∈ Ico 1 256, g n ≤ 226351 := by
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
  have h64 := g_sixty_four_le_419
  have h128 := g_one_hundred_twenty_eight_le_73365
  have hprefix : (∑ n ∈ Ico 1 256, g n) = cumulativeWithoutPredecessor 8 + g 128 :=
    cumulative_eq_without_predecessor_add (m := 8) (by decide)
  have hstep : cumulativeWithoutPredecessor 8 = cumulativeWithoutPredecessor 7 + g 64 +
      ∑ n ∈ Ico 129 256, g n := cumulativeWithoutPredecessor_succ (m := 7) (by decide)
  rw [hprefix, hstep, ← hsplit]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hseven h64)
    (Nat.add_le_add hordinary hexceptional)) h128

set_option maxRecDepth 4096 in
/-- All orders other than 256 and the remaining exceptional orders
contribute at most 817129 classes. -/
private theorem cumulative_nine_without_predecessor_le_residual_817129 :
    cumulativeWithoutPredecessor 9 ≤ 817129 + ∑ n ∈ cumulativeNineRemainingOrders, g n := by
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
  have hlower := cumulative_nine_lower_half_le_226351
  have hstep : cumulativeWithoutPredecessor 9 = cumulativeWithoutPredecessor 8 + g 128 +
      ∑ n ∈ Ico 257 512, g n := cumulativeWithoutPredecessor_succ (m := 8) (by decide)
  have hprefix : (∑ n ∈ Ico 1 256, g n) = cumulativeWithoutPredecessor 8 + g 128 :=
    cumulative_eq_without_predecessor_add (m := 8) (by decide)
  rw [hstep, ← hprefix, ← hsplit]
  calc
    _ ≤ 226351 + (143018 + (447760 + ∑ n ∈ cumulativeNineRemainingOrders, g n)) :=
      Nat.add_le_add hlower (Nat.add_le_add hregular (Nat.add_le_add hresolved le_rfl))
    _ = _ := by omega

/-- The orders below 512, omitting the predecessor power 256, contribute at most 8232168 classes. -/
theorem cumulative_nine_without_predecessor_le_8232168 : cumulativeWithoutPredecessor 9 ≤ 8232168 := by
  have hcount := cumulative_nine_without_predecessor_le_residual_817129
  unfold cumulativeNineRemainingOrders at hcount
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at hcount
  have h270 := g_two_hundred_seventy_le_120
  have h288 := g_two_hundred_eighty_eight_le_564702
  have h300 := g_three_hundred_le_of_cube_one_actions
  have h306 := g_three_hundred_six_le_64
  have h324 := g_three_hundred_twenty_four_le_187311
  have h336 := g_three_hundred_thirty_six_le_93864
  have h350 := g_three_hundred_fifty_le_128
  have h360 := g_three_hundred_sixty_le_285194
  have h384 := g_three_hundred_eighty_four_le_2958358
  have h392 := g_three_hundred_ninety_two_le_of_complement_rank
  have h400 := g_four_hundred_le_124160
  have h432 := g_four_hundred_thirty_two_le_669172
  have h480 := g_four_hundred_eighty_le_1187091
  have h486 := g_four_hundred_eighty_six_le_237032
  have h504 := g_five_hundred_four_le_873880
  omega

end Erdos1160

/--
info: 'Erdos1160.cumulative_nine_without_predecessor_le_8232168' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_nine_without_predecessor_le_8232168
