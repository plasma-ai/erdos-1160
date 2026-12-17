module

public import Erdos1160.FullIndexPrimeSylowFixed
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderHundred
import Erdos1160.OrderNinetySixComparison
import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderOneHundredSixtyTwo
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.PrimeTimesSmaller

/-!
# Full-index counts in the exponent-eleven upper half

The fixed Sylow criterion rules out a nonnormal Sylow subgroup at nine
orders where the Sylow congruence alone allows the full index.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_forty_two_le : g 42 ≤ 12 := by
  have h := g_prime_mul_le_of_lt Nat.prime_seven (m := 6) (by decide) (by decide)
  simpa only [g_six, Nat.reduceMul] using h

private theorem g_two_hundred_sixty_le : g 260 ≤ 160 := by
  have h20 := g_prime_mul_le_of_lt Nat.prime_five (m := 4) (by decide) (by decide)
  rw [g_four] at h20
  have h := g_prime_mul_le_of_unique_sylow_count (p := 13) (m := 20) (by decide) (by decide)
    (by
      intro d hd he
      let i : Fin 21 := ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩
      have hc : ∀ i : Fin 21, i.val ∣ 20 → i.val ≡ 1 [MOD 13] → i.val = 1 := by decide +kernel
      exact hc i hd he)
  exact h.trans (Nat.mul_le_mul_left _ h20)

/-- The nine orders covered by the full-index transfer criterion. -/
def cumulativeElevenFullIndexOrders : Finset ℕ :=
  {1100, 1134, 1365, 1722, 1755, 1820, 1824, 1872, 2040}

private def orderCap : ℕ → ℕ
  | 1100 => 30000
  | 1134 => 2472768
  | 1365 => 1575
  | 1722 => 504
  | 1755 => 50895
  | 1820 => 41600
  | 1824 => 51744
  | 1872 => 2490048
  | 2040 => 35640
  | _ => 0

private theorem group_count_le (n : ℕ) (hn : n ∈ cumulativeElevenFullIndexOrders) :
    g n ≤ orderCap n := by
  simp only [cumulativeElevenFullIndexOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 11) (m := 100) (q := 5) (a := 2)
      (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_hundred_le_three_hundred)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 7) (m := 162) (q := 3) (a := 4)
      (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_one_hundred_sixty_two_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 13) (m := 105) (q := 7) (a := 1)
      (k := 15) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_one_hundred_five_le_fifteen)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 41) (m := 42) (q := 7) (a := 1)
      (k := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_forty_two_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 5) (m := 351) (q := 13) (a := 1)
      (k := 27) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_three_hundred_fifty_one_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 7) (m := 260) (q := 13) (a := 1)
      (k := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_two_hundred_sixty_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 19) (m := 96) (q := 2) (a := 5)
      (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_ninety_six_le_five_hundred_thirty_nine)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 13) (m := 144) (q := 3) (a := 2)
      (k := 16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_one_hundred_forty_four_le)
  · exact (g_prime_mul_le_of_full_index_sylow_fixed (p := 17) (m := 120) (q := 5) (a := 1)
      (k := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul_left _ g_one_hundred_twenty_le_two_hundred_ninety_seven)

/-- The nine full-index transfer orders contribute at most 5174774 classes. -/
theorem cumulative_eleven_full_index_subtotal_le :
    (∑ n ∈ cumulativeElevenFullIndexOrders, g n) ≤ 5174774 := by
  calc
    _ ≤ ∑ n ∈ cumulativeElevenFullIndexOrders, orderCap n := sum_le_sum group_count_le
    _ = _ := by decide +kernel

/-- info: 'Erdos1160.cumulative_eleven_full_index_subtotal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_full_index_subtotal_le

end Erdos1160
