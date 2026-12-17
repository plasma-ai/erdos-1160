module

public import Erdos1160.FifteenCharacterExclusions
public import Erdos1160.FifteenFreeCosetExclusions
public import Erdos1160.FifteenLinkedSimpleTriples
public import Erdos1160.FifteenOrder22356Simple
public import Erdos1160.FifteenOrder31360Simple
public import Erdos1160.FifteenOrder32076Simple
public import Erdos1160.FifteenOrder32736Simple
public import Erdos1160.FifteenPairIncidenceExclusions
public import Erdos1160.FifteenPrimePairSimpleRows
public import Erdos1160.FifteenPrimeSuccessorSimpleCounts
public import Erdos1160.FifteenProperFactorInventory
public import Erdos1160.FifteenPrunedInverseFusion
public import Erdos1160.FifteenRepeatedSimpleOrders
public import Erdos1160.FifteenSylowDegreeCounts
public import Erdos1160.Order16576Simple
public import Erdos1160.Order17424SylowExclusion
public import Erdos1160.Order21560SylowExclusion
public import Erdos1160.Order21600Simple
public import Erdos1160.Order24864SimpleCount
public import Erdos1160.Order25920SimpleCount
public import Erdos1160.Order28224Quotient
public import Erdos1160.Order28800Simple
public import Erdos1160.Order29120SimpleCount
public import Erdos1160.Order31020Simple
public import Erdos1160.Order32400Simple
public import Erdos1160.PointwiseFifteen
public import Erdos1160.PrimePairClassCount
public import Erdos1160.PrimeSuccessorCubicModels
public import Erdos1160.SylowIndexCondition
import all Erdos1160.FiniteRangeSupportedRows

/-!
# Simple groups in the interval between the fourteenth and fifteenth powers of two

First remove the orders for which the whole count or the nonsolvable count
is available. Apply the simple divisor tests at the order itself. Repeated
cycles, pairs of primes and bounds from permutation actions account for
further orders. Character degrees and involution class products exclude 72 more
using Sylow subgroups of prime order or order four. At orders 21600,
28224, 28800 and 32400 count intersections of Sylow subgroups of prime-square
order. When those at order 28800 intersect trivially, use character degrees.
-/

@[expose] public section

open Finset Erdos1160.SeedFifteen

namespace Erdos1160.FiniteRange

/-- The only remaining simple group count for the comparison at exponent fifteen. -/
def fifteenSimpleOrders : Finset ℕ := {20160}

/-- At order 24864 the permutation bound requires four additional bits. -/
def simpleCap (n : ℕ) : ℕ := if n = 24864 then 2 ^ 148 else 2 ^ 144

private def sharedExclusions : List ℕ := [
  16500, 18000, 18252, 20280, 20328, 21000, 21780, 22308, 22500, 22932, 24696, 27040, 27104,
  28000, 29160]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem shared_exclusions : ∀ n ∈ sharedExclusions,
    ∃ p ∈ n.primeFactors, SylowDegreeTest n p 1 := by
  decide +kernel

/-- Orders with an explicit upper bound from permutation actions. -/
def countedOrders : List ℕ := [
  16576, 17220, 17424, 18468, 18720, 18816, 18960, 19440, 19600, 20400, 20412, 21168, 21384,
  21560, 21888, 22356, 22400, 24000, 24360, 24640, 24864, 24948, 25308, 25344, 25500, 25560,
  25920, 26112, 26460, 27000, 28160, 29120, 29760, 30576, 30624, 31020, 31360, 31752, 31824,
  32040, 32076, 32340, 32736]

/-- Only orders with a permutation bound use part of the allowance. -/
def knownSimpleCap (n : ℕ) : ℕ := if n ∈ countedOrders then simpleCap n else 0

private theorem counted_simple_le {n : ℕ} (hn : n ∈ countedOrders) :
    gWith (fun G => IsSimpleGroup G) n ≤ simpleCap n := by
  simp only [countedOrders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gWith_order16576_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order17220_simple_le.trans (by decide +kernel)
  · exact gWith_order17424_simple_eq_zero.le.trans (by decide +kernel)
  · exact simple_18468_le.trans (by decide +kernel)
  · exact gWith_order18720_simple_le.trans (by decide +kernel)
  · exact simple_18816_le.trans (by decide +kernel)
  · exact gWith_order18960_simple_le.trans (by decide +kernel)
  · exact simple_19440_le.trans (by decide +kernel)
  · exact SeedFifteen.simple_19600_eq_zero.le.trans (by decide +kernel)
  · exact simple_20400_eq_zero.le.trans (by decide +kernel)
  · exact simple_20412_le.trans (by decide +kernel)
  · exact SeedFifteen.simple_21168_eq_zero.le.trans (by decide +kernel)
  · exact simple_21384_le.trans (by decide +kernel)
  · exact gWith_order21560_simple_eq_zero.le.trans (by decide +kernel)
  · exact simple_21888_eq_zero.le.trans (by decide +kernel)
  · exact simple_zero_22356.le.trans (by decide +kernel)
  · exact SeedFifteen.simple_22400_eq_zero.le.trans (by decide +kernel)
  · exact simple_24000_le.trans (by decide +kernel)
  · exact gWith_order24360_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order24640_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order24864_simple_le.trans (by decide +kernel)
  · exact gWith_order24948_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order25308_simple_le.trans (by decide +kernel)
  · exact simple_25344_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order25500_simple_le.trans (by decide +kernel)
  · exact gWith_order25560_simple_le.trans (by decide +kernel)
  · exact Order25920.gWith_order25920_simple_le.trans (by decide +kernel)
  · exact gWith_order26112_simple_le.trans (by decide +kernel)
  · exact SeedFifteen.simple_26460_eq_zero.le.trans (by decide +kernel)
  · exact simple_27000_le.trans (by decide +kernel)
  · exact gWith_order28160_simple_le.trans (by decide +kernel)
  · exact Order29120.gWith_order29120_simple_le.trans (by decide +kernel)
  · exact gWith_order29760_simple_eq_zero.le.trans (by decide +kernel)
  · exact SeedFifteen.simple_30576_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order30624_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order31020_simple_eq_zero.le.trans (by decide +kernel)
  · exact simple_zero_31360.le.trans (by decide +kernel)
  · exact SeedFifteen.simple_31752_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order31824_simple_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order32040_simple_le.trans (by decide +kernel)
  · exact simple_zero_32076.le.trans (by decide +kernel)
  · exact simple_32340_eq_zero.le.trans (by decide +kernel)
  · exact gWith_order32736_simple_le.trans (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem simple_order_cover : ∀ n ∈ fifteenCandidateList,
    n ∈ fifteenSimpleOrders ∨ n = 21600 ∨ n = 28224 ∨ n = 28800 ∨ n = 32400 ∨
    n ∈ characterExclusions ∨ n ∈ countedOrders ∨
    n ∈ sharedExclusions ∨ n ∈ repeatedSimpleOrders ∨
    n ∈ pairIncidenceExcludedOrders ∨ n ∈ insert 24576 certifiedFifteenOrders.toFinset ∨
    n ∈ fifteenPaidNonsolvableOrders ∨ n ∈ fifteenInverseFusionOrders ∨
    ¬ HasFrobeniusPrimeWitness n 2 ∨ ExcludedByDivisorTest n := by
  decide +kernel

/-- Membership in the single-socle remainder entails membership in the original
list of candidates and excludes all three orders already counted separately. -/
theorem fifteen_candidate_of_remaining {n : ℕ} (hn : n ∈ fifteenPointwiseNonsolvableOrders) :
    n ∈ fifteenCandidates ∧ n ∉ fifteenPaidNonsolvableOrders ∧ n ≠ 24576 := by
  obtain ⟨hn, hp⟩ := mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
  obtain ⟨hc, ht⟩ := mem_sdiff.mp (mem_inter.mp (mem_filter.mp hn).1).2
  exact ⟨hc, hp, fun h => ht (h ▸ mem_insert_self ..)⟩

/-- Each remaining order outside the list has a bounded simple group count. -/
theorem simple_count_le_of_not_mem {n : ℕ} (hn : n ∈ fifteenPointwiseNonsolvableOrders)
    (h : n ∉ fifteenSimpleOrders) :
    gWith (fun G => IsSimpleGroup G) n ≤ knownSimpleCap n := by
  obtain ⟨hn, hi⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hf⟩ := mem_filter.mp hn
  obtain ⟨hn, hp⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hr⟩ := mem_filter.mp hn
  obtain ⟨hc, ht⟩ := mem_sdiff.mp (mem_inter.mp hn).2
  rcases simple_order_cover n (List.mem_toFinset.mp hc) with
    he | rfl | rfl | rfl | rfl | he | he | he | he | he | he | he | he | he | he
  · exact (h he).elim
  · exact Order21600.simple_21600_eq_zero.le.trans (Nat.zero_le _)
  · exact Order28224.simple_28224_eq_zero.le.trans (Nat.zero_le _)
  · exact Order28800.simple_28800_eq_zero.le.trans (Nat.zero_le _)
  · exact Order32400.simple_32400_eq_zero.le.trans (Nat.zero_le _)
  · exact (simple_zero_of_character_exclusion he).le.trans (Nat.zero_le _)
  · rw [knownSimpleCap, ite_eq_left he]
    exact counted_simple_le he
  · exact (simple_zero_of_sylow_degree_test (shared_exclusions n he)).le.trans (Nat.zero_le _)
  · exact (simple_zero_of_mem_repeatedSimpleOrders he).le.trans (Nat.zero_le _)
  · exact (simple_zero_of_mem_pairIncidenceExcludedOrders he).le.trans (Nat.zero_le _)
  · exact (ht he).elim
  · exact (hp he).elim
  · exact (hi he).elim
  · exact (he hf).elim
  · have hlo : 16384 < n := (mem_Ico.mp (mem_inter.mp hn).1).1
    have hd : 2 ∣ n := even_iff_two_dvd.mp hr.1
    change (classesWith (fun G => IsSimpleGroup G) n).ncard ≤ _
    suffices classesWith (fun G => IsSimpleGroup G) n = ∅ by simp [this]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro hsol
      let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩
      have hprime : n.Prime := hG ▸ IsSimpleGroup.prime_card
      rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
    exact excludedByDivisorTest_false G hns (hG ▸ he)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.simple_count_le_of_not_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.simple_count_le_of_not_mem
