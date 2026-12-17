module

public import Erdos1160.CumulativePredecessor

import Erdos1160.IndexTwoPrimeActions
import Erdos1160.OrderEighty
import Erdos1160.OrderEightyFour
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderHundredSharp
import Erdos1160.OrderNinetySixComparison
import Erdos1160.OrderOneHundredEight
import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderOneHundredTwentySix
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderSeventyFiveSharp
import Erdos1160.OrderSeventyTwo
import all Erdos1160.StrictSevenOrdinaryCounts

/-!
# The remaining counts for the first strict cumulative comparison
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The six orders whose contributions remain separate in the subtotal below 128. -/
noncomputable def cumulativeSevenUnbudgetedOrders : Finset ℕ := {32, 72, 80, 96, 108, 120}

private noncomputable def revisedOrders : Finset ℕ := {66, 70, 75, 81, 84, 90, 100, 102, 105, 112, 125, 126}

private def revisedValue : ℕ → ℕ
  | 66 | 70 | 102 => 4
  | 75 => 3
  | 81 | 105 => 15
  | 84 => 27
  | 90 => 10
  | 100 => 16
  | 112 => 70
  | 125 => 5
  | 126 => 34
  | _ => 0

private noncomputable def revisedCap (n : ℕ) : ℕ :=
  if n ∈ revisedOrders then revisedValue n else strictSevenOrdinaryCap n

private theorem g_le_revised_seven_cap {n : ℕ} (hn : n ∈ Ico 1 128) (h64 : n ≠ 64)
    (hu : n ∉ cumulativeSevenUnbudgetedOrders) : g n ≤ revisedCap n := by
  by_cases hr : n ∈ revisedOrders
  · simp only [revisedOrders, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g_sixty_six_le_four
    · exact g_seventy_le_four
    · exact g_seventy_five_le_three
    · exact g_eighty_one_le_15
    · exact g_eighty_four_le_twenty_seven
    · exact g_ninety_le_ten
    · exact g_hundred_le_sixteen
    · exact g_one_hundred_two_le_four
    · exact g_one_hundred_five_le_fifteen
    · exact g_one_hundred_twelve_le_seventy
    · exact g_one_hundred_twenty_five_le_five
    · exact g_one_hundred_twenty_six_le
  · have hsub : strictSevenExceptionalOrders ⊆ insert 64 (cumulativeSevenUnbudgetedOrders ∪ revisedOrders) := by
      decide +kernel
    have he : n ∉ strictSevenExceptionalOrders := by
      intro he
      rcases mem_insert.mp (hsub he) with hn | hn
      · exact h64 hn
      · exact (mem_union.mp hn).elim hu hr
    rw [revisedCap, ite_eq_right hr]
    exact g_strict_seven_ordinary_le (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 he

/-- The listed orders contribute at most 910 after removing the dyadic predecessor. -/
theorem cumulative_seven_without_predecessor_le_refined :
    cumulativeWithoutPredecessor 7 ≤ 910 + ∑ n ∈ cumulativeSevenUnbudgetedOrders, g n := by
  let s := (Ico 1 128).erase 64
  let E := cumulativeSevenUnbudgetedOrders
  have hsubset : E ⊆ s := by decide +kernel
  have hfilter : s.filter (fun n => n ∈ E) = E := by
    ext n
    simp only [mem_filter]
    exact ⟨And.right, fun hn => ⟨hsubset hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not s (fun n => n ∈ E) g
  rw [hfilter] at hsplit
  have hbound : ∑ n ∈ s with n ∉ E, g n ≤ 910 := calc
    _ ≤ ∑ n ∈ s with n ∉ E, revisedCap n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hs, hu⟩ := mem_filter.mp hn
      obtain ⟨h64, hn⟩ := mem_erase.mp hs
      exact g_le_revised_seven_cap hn h64 hu
    _ = _ := by decide +kernel
  change (∑ n ∈ s, g n) ≤ 910 + ∑ n ∈ E, g n
  omega

/-- The current order-by-order caps give a subtotal of at most 2903. -/
theorem cumulative_seven_without_predecessor_le_2903 :
    cumulativeWithoutPredecessor 7 ≤ 2903 := by
  have hremaining : ∑ n ∈ cumulativeSevenUnbudgetedOrders, g n ≤ 1993 := by
    have h32 := g_thirty_two_le_ninety_five
    have h72 := g_seventy_two_le_two_hundred_ninety_one
    have h80 := g_eighty_le_two_hundred_fifty_two
    have h96 := g_ninety_six_le_five_hundred_thirty_nine
    have h108 := g_one_hundred_eight_le_519
    have h120 := g_one_hundred_twenty_le_two_hundred_ninety_seven
    simp [cumulativeSevenUnbudgetedOrders, sum_insert]
    omega
  exact cumulative_seven_without_predecessor_le_refined.trans (Nat.add_le_add_left hremaining 910)

end Erdos1160

/-- info: 'Erdos1160.cumulative_seven_without_predecessor_le_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_seven_without_predecessor_le_refined
