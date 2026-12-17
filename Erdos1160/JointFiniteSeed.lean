module

public import Erdos1160.CumulativeElevenRemainingOrders
public import Erdos1160.CumulativeTen
public import Erdos1160.CumulativeTwelveNonpowers
public import Erdos1160.Order1024RankSixFrattiniCount

import all Erdos1160.CumulativeElevenResidualBudget
import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveNonpowers
import Erdos1160.Order1232Count
import Erdos1160.Order1296Count
import Erdos1160.Order1320Count
import Erdos1160.Order1404Count
import Erdos1160.OrderFifteenSeventyFive
import Erdos1160.Order3072DihedralLangCount
import Erdos1160.OrderFifteenHundredCount
import Erdos1160.Order1584Count
import Erdos1160.Order1716Count
import Erdos1160.OrderOneThousandEightHundredFortyEight
import Erdos1160.OrderOneThousandEightHundredThirtySix
import Erdos1160.OrderOneThousandFiftySix
import Erdos1160.OrderOneThousandFiftyThree
import Erdos1160.OrderOneThousandFiveHundredTwenty
import Erdos1160.OrderOneThousandNineHundredSixty
import Erdos1160.OrderOneThousandOneHundredFour
import Erdos1160.OrderOneThousandOneHundredSeventySix
import Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import Erdos1160.OrderTwelveHundred
import Erdos1160.PrimeSquareMixedTransferCounts
import Erdos1160.SixtyPrimeSylowFive

/-!
# The remaining counts for the finite comparison through exponent twelve
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Upper-half orders whose counts are included in the exponent-eleven allowance. -/
def finiteSeedCountedElevenOrders : Finset ℕ :=
  {1053, 1056, 1104, 1140, 1176, 1200, 1224, 1232, 1296, 1320,
   1400, 1404, 1452, 1500, 1520, 1575, 1584, 1716, 1740, 1764,
   1836, 1848, 1960}

/-- Orders in the upper half at exponent eleven whose counts remain to be bounded. -/
def finiteSeedElevenOrders : Finset ℕ := cumulativeElevenRemainingOrders \ finiteSeedCountedElevenOrders

/-- Orders in the upper half at exponent twelve after charging the order-3072 bound. -/
def finiteSeedTwelveOrders : Finset ℕ := cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders \ {3072}

private theorem countedElevenOrders_subset : (finiteSeedCountedElevenOrders : Finset ℕ) ⊆ cumulativeElevenRemainingOrders := by
  intro n hn
  simp only [finiteSeedCountedElevenOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cumulativeElevenRemainingOrders, cumulativeElevenOutstandingWithoutFourMixedOrders,
      cumulativeElevenOutstandingWithout1600And1728, cumulativeElevenOutstandingOrders,
      cumulativeElevenResidualOrders, countedOrders, mem_sdiff, mem_filter, mem_erase, mem_Ico] <;>
    decide +kernel

set_option maxHeartbeats 30000 in
private theorem order3072_mem_cumulativeTwelveResidualOrders :
    3072 ∈ cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders := by
  apply mem_filter.mpr
  refine ⟨?_, ?_⟩
  · exact mem_Ico.mpr ⟨by decide, by decide⟩
  intro h
  generalize hp : upperPrime 3072 = candidate at h
  cases candidate with
  | none => contradiction
  | some p =>
    obtain ⟨hallowed, hcert⟩ := choose_sylow_prime_spec hp
    have hprime : p.Prime := hcert.2.1
    have hdvd : p ∣ 2 ^ 10 * 3 := ⟨3072 / p, hcert.1⟩
    have hcofactor : 3072 / p ≤ 128 ∨ 3072 / p ∈ largerCofactors :=
      of_decide_eq_true hallowed
    rcases hprime.dvd_mul.mp hdvd with htwo | hthree
    · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
        (hprime.dvd_of_dvd_pow htwo)
      subst p
      exact (by decide : ¬ (1536 ≤ 128 ∨ 1536 ∈ largerCofactors)) hcofactor
    · have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hthree
      subst p
      exact (by decide : ¬ (1024 ≤ 128 ∨ 1024 ∈ largerCofactors)) hcofactor

private theorem sum_le_of_sdiff {s t : Finset ℕ} {a b : ℕ} (ht : t ⊆ s)
    (hRest : ∑ n ∈ s \ t, g n ≤ a) (hCount : ∑ n ∈ t, g n ≤ b) :
    ∑ n ∈ s, g n ≤ a + b := by
  rw [← sum_sdiff ht]
  exact Nat.add_le_add hRest hCount

set_option maxRecDepth 4000 in
private theorem finite_seed_eleven_upper_le
    (h : ∑ n ∈ finiteSeedElevenOrders, g n ≤ 381279205683300) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  have hcount : ∑ n ∈ finiteSeedCountedElevenOrders, g n ≤ 4053133055236 := by
    rw [finiteSeedCountedElevenOrders, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h1053 := g_one_thousand_fifty_three_le
    have h1056 := g_one_thousand_fifty_six_le
    have h1104 := g_one_thousand_one_hundred_four_le
    have h1140 := g_order1140_le
    have h1176 := g_one_thousand_one_hundred_seventy_six_le
    have h1200 := g_twelve_hundred_le
    have h1224 := g_one_thousand_two_hundred_twenty_four_sharp_le
    have h1232 := order1232_le
    have h1296 := g_order1296_le
    have h1320 := order1320_le
    have h1400 := g_order1400_le
    have h1404 := order1404_le
    have h1452 := g_order1452_le
    have h1500 := g_fifteen_hundred_le
    have h1520 := g_one_thousand_five_hundred_twenty_le
    have h1575 := g_fifteen_seventy_five_le
    have h1584 := g_order1584_le
    have h1716 := g_order1716_le
    have h1740 := g_order1740_le
    have h1764 := g_order1764_le
    have h1836 := g_one_thousand_eight_hundred_thirty_six_le
    have h1848 := g_one_thousand_eight_hundred_forty_eight_le
    have h1960 := g_one_thousand_nine_hundred_sixty_le
    omega
  exact cumulative_eleven_other_upper_le_of_remaining_counts
    (sum_le_of_sdiff countedElevenOrders_subset h hcount)

/-- The exponent-eleven comparison uses only the remaining upper-half counts. -/
theorem cumulative_eleven_of_finiteSeedEleven_count
    (h : ∑ n ∈ finiteSeedElevenOrders, g n ≤ 381279205683300) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_loose_count_bounds (cumulativeWithoutPredecessor_ten_le.trans (by decide))
    order1536_le_two_pow49 (finite_seed_eleven_upper_le h)

/-- The remaining counts give the strict comparison through exponent twelve.
The order-1024 input bounds the term at order 3072. -/
theorem finiteCumulative_thirteen_of_remaining_counts
    (h11 : ∑ n ∈ finiteSeedElevenOrders, g n ≤ 381279205683300)
    (h12 : ∑ n ∈ finiteSeedTwelveOrders, g n ≤ 419563840056492951174)
    (h1024 : gWith Order1024RankFourFiveResidual 1024 ≤ 18591709788034998) : FiniteCumulative 13 := by
  have hupper := finite_seed_eleven_upper_le h11
  have hcount₁₂ : ∑ n ∈ ({3072} : Finset ℕ), g n ≤ 2 ^ 67 := by
    rw [sum_singleton]
    exact order3072_le_two_pow67_of_order1024 (order1024_le_two_pow56_of_rank_four_five_frattini_residual h1024)
  have hrest := sum_le_of_sdiff (singleton_subset_iff.mpr order3072_mem_cumulativeTwelveResidualOrders) h12 hcount₁₂
  have hprefix := cumulativeWithoutPredecessor_ten_le
  have hnonpowers := cumulative_twelve_nonpowers_le_of_residual hprefix order1536_le_two_pow49 hupper hrest
  exact finiteCumulative_thirteen_of_early_comparisons (cumulative_eleven_of_finiteSeedEleven_count h11)
    (cumulative_twelve_of_early_nonpower_bound hnonpowers)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_remaining_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_remaining_counts

/-- info: 'Erdos1160.cumulative_eleven_of_finiteSeedEleven_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_finiteSeedEleven_count
