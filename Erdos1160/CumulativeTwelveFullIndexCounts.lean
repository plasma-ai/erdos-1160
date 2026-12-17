module

public import Erdos1160.JointFiniteSeedAfter3840And2304

import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.JointFiniteSeedAfter3840And2304
import all Erdos1160.JointFiniteSeedAfter3840
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.FullIndexPrimeSylowFixed
import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderOneHundredSixtyTwoSharp
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderSeventyFiveSharp
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.OrderThreeHundredSharp
import Erdos1160.OrderThreeHundredTwentySharp
import Erdos1160.OrderTwoHundredTen
import Erdos1160.PointwiseSix
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.PrimeTimesSmaller

/-!
# Full-index Sylow counts in the exponent-twelve upper half

The Sylow count is one or the full index at each of the listed orders. A
fixed Sylow subgroup in the transfer complement forces the action to be
trivial except at order 3875, where the full-index split count suffices.
-/

public section

open Finset

namespace Erdos1160

private theorem g_117_le : g 117 ≤ 18 := by
  have h := g_prime_mul_le_of_lt (p := 13) (m := 9) (by decide) (by decide) (by decide)
  simpa only [g_nine, Nat.reduceMul] using h

private theorem g_153_le : g 153 ≤ 18 := by
  have h := g_prime_mul_le_of_lt (p := 17) (m := 9) (by decide) (by decide) (by decide)
  simpa only [g_nine, Nat.reduceMul] using h

private theorem g_154_le : g 154 ≤ 14952 := by
  have h14 : g 14 ≤ 1068 :=
    (pointwise_le_six (n := 14) (m := 6) (by decide) (by decide) (by decide)).trans g_sixty_four_le_1068
  have h := g_prime_mul_le_of_unique_sylow_count (p := 11) (m := 14) (by decide) (by decide)
    (fun _ => unique_sylow_count_of_check (p := 11) (m := 14) (by decide) (by decide) (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ h14)

private theorem g_364_le : g 364 ≤ 55536 := by
  have h52 : g 52 ≤ 1068 :=
    (pointwise_le_six (n := 52) (m := 6) (by decide) (by decide) (by decide)).trans g_sixty_four_le_1068
  have h := g_prime_mul_le_of_unique_sylow_count (p := 7) (m := 52) (by decide) (by decide)
    (fun _ => unique_sylow_count_of_check (p := 7) (m := 52) (by decide) (by decide) (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ h52)

private theorem g_476_le : g 476 ≤ 29904 := by
  have h28 : g 28 ≤ 1068 :=
    (pointwise_le_six (n := 28) (m := 6) (by decide) (by decide) (by decide)).trans g_sixty_four_le_1068
  have h := g_prime_mul_le_of_unique_sylow_count (p := 17) (m := 28) (by decide) (by decide)
    (fun _ => unique_sylow_count_of_check (p := 17) (m := 28) (by decide) (by decide) (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ h28)

/-- The seventeen orders covered by the full-index Sylow count. -/
def cumulativeTwelveFullIndexOrders : Finset ℕ :=
  {2256, 2310, 2380, 2457, 2552, 2618, 2775, 2862, 2907, 3393, 3520, 3540, 3726, 3875, 3900, 3990, 4004}

private def orderCap : ℕ → ℕ
  | 2256 => 3024
  | 2310 => 75600
  | 2380 => 14234304
  | 2457 => 50895
  | 2552 => 1056
  | 2618 => 2302608
  | 2775 => 225
  | 2862 => 1620
  | 2907 => 2754
  | 3393 => 2106
  | 3520 => 26652160
  | 3540 => 1740
  | 3726 => 155520
  | 3875 => 9766250
  | 3900 => 47309100
  | 3990 => 75600
  | 4004 => 20215104
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group_count_le (n : ℕ) (hn : n ∈ cumulativeTwelveFullIndexOrders) :
    g n ≤ orderCap n := by
  simp only [cumulativeTwelveFullIndexOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 47) (m := 48) (q := 3) (a := 1) (k := 16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_forty_eight_le_sixty_three)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 11) (m := 210) (q := 7) (a := 1) (k := 30)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_two_hundred_ten_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 5) (m := 476) (q := 17) (a := 1) (k := 28)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_476_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 7) (m := 351) (q := 13) (a := 1) (k := 27)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_three_hundred_fifty_one_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 29) (m := 88) (q := 11) (a := 1) (k := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_eighty_eight_le_twelve)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 17) (m := 154) (q := 11) (a := 1) (k := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_154_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 37) (m := 75) (q := 5) (a := 2) (k := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_seventy_five_le_three)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 53) (m := 54) (q := 3) (a := 3) (k := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_fifty_four_le_thirty)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 19) (m := 153) (q := 17) (a := 1) (k := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_153_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 29) (m := 117) (q := 13) (a := 1) (k := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_117_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 11) (m := 320) (q := 5) (a := 1) (k := 64)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_three_hundred_twenty_le_83288)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 59) (m := 60) (q := 5) (a := 1) (k := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_sixty_le_twenty_nine)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 23) (m := 162) (q := 3) (a := 4) (k := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_one_hundred_sixty_two_le_960)
  · have h := g_prime_mul_le_of_full_index_sylow_count (p := 31) (m := 125)
      (by decide) (by decide) (by decide)
      (full_index_count_of_finite (by decide) (by decide +kernel))
    exact (h.trans (Nat.mul_le_mul_left _ g_one_hundred_twenty_five_le_five)).trans_eq (by decide +kernel)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 13) (m := 300) (q := 5) (a := 2) (k := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_three_hundred_le_of_cube_one_actions)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 19) (m := 210) (q := 7) (a := 1) (k := 30)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_two_hundred_ten_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 11) (m := 364) (q := 13) (a := 1) (k := 28)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_364_le)

/-- The seventeen full-index orders contribute at most 120,849,666 classes. -/
theorem cumulative_twelve_full_index_subtotal_le :
    (∑ n ∈ cumulativeTwelveFullIndexOrders, g n) ≤ 120849666 := by
  calc
    _ ≤ ∑ n ∈ cumulativeTwelveFullIndexOrders, orderCap n := sum_le_sum group_count_le
    _ = _ := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem fullIndexOrders_subset :
    cumulativeTwelveFullIndexOrders ⊆ finiteSeedTwelveAfter3840And2304Orders := by
  intro n hn
  simp only [cumulativeTwelveFullIndexOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [finiteSeedTwelveAfter3840And2304Orders, finiteSeedTwelveAfter3840Orders,
      finiteSeedTwelveAfterExpandedPrimeOrders, finiteSeedTwelveOrders, cumulativeTwelveResidualOrders,
      cumulativeTwelveUpperOrders, mem_erase, mem_sdiff, mem_filter, mem_Ico, mem_singleton] <;>
    decide +kernel

/-- The exponent-twelve orders remaining after the full-index counts. -/
noncomputable def finiteSeedTwelveAfterFullIndexOrders : Finset ℕ :=
  finiteSeedTwelveAfter3840And2304Orders \ cumulativeTwelveFullIndexOrders

/-- Add the verified full-index counts to the remaining exponent-twelve subtotal. -/
theorem finiteSeedTwelve_sum_le_add_full_index {B : ℕ}
    (h : ∑ n ∈ finiteSeedTwelveAfterFullIndexOrders, g n ≤ B) :
    ∑ n ∈ finiteSeedTwelveAfter3840And2304Orders, g n ≤ B + 120849666 := by
  rw [← sum_sdiff fullIndexOrders_subset, ← finiteSeedTwelveAfterFullIndexOrders]
  exact Nat.add_le_add h cumulative_twelve_full_index_subtotal_le

/-- The full-index count narrows the subtotal for the two-rank finite seed. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_full_index
    (h12 : ∑ n ∈ finiteSeedTwelveAfterFullIndexOrders, g n ≤ 388606702982131437803)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304
    ((finiteSeedTwelve_sum_le_add_full_index h12).trans_eq (by decide +kernel)) h1024

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_full_index_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_full_index_subtotal_le

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_full_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_full_index
