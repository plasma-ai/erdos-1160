module

public import Erdos1160.SeedFourteenPrimeResidualCoverage
public import Erdos1160.SeedFourteenCrossSylowSubtotal
public import Erdos1160.SeedFourteenEightSocleRows
import all Erdos1160.SeedFourteenEightSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedThirteenInverseFusionRows

@[expose] public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The remaining nonsolvable orders after the certified transfer, Sylow and socle rows. -/
def remainingNonsolvableOrders : Finset ℕ := [
    8400, 8424, 8580, 8640, 8800, 9000, 9072, 9240, 9360, 9408, 9504, 9520,
    9600, 9720, 9828, 9900, 9920, 10080, 10208, 10296, 10500, 10584, 10752, 10800,
    10920, 10944, 11016, 11088, 11100, 11200, 11232, 11340, 11448, 11520, 11628, 11700,
    11760, 11880, 12000, 12096, 12144, 12180, 12240, 12320, 12432, 12480, 12600, 12636,
    12672, 12960, 13200, 13440, 13500, 13608, 13728, 13776, 13800, 13860, 13944, 14000,
    14040, 14080, 14112, 14400, 14560, 14592, 14700, 14784, 14880, 14904, 14976, 15120,
    15200, 15288, 15312, 15360, 15400, 15444, 15600, 15840, 15876, 15960, 16020, 16128,
    16200, 16320, 16380].toFinset

private abbrev ruledOutByDivisors (n : ℕ) := ∀ m ∈ socleFactoredDivisors n,
  impossibleProper m ∨ m = 760 ∨ squareFailure m

private theorem not_remaining_of_divisor_tests {n : ℕ} (h : ruledOutByDivisors n) :
    ¬ remainingNonsolvable n := by
  rintro ⟨_, hn⟩
  apply hn
  intro m hm
  rcases h m (socleFactoredDivisors_eq n ▸ hm) with he | he | he
  · exact Or.inl (impossibleProper_sound he)
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (by
      simpa only [squareObstruction, squareFailure, socleFactoredDivisors_eq, Nat.primeFactorsList_count_eq] using he))

private def divisorTestRows0 : List ℕ := [8448, 8464, 8664, 8704, 8712, 8748, 8788, 8832, 8836, 9100]

private theorem divisor_tests_0 : ∀ n ∈ divisorTestRows0, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows1 : List ℕ := [9216, 9248, 9464, 9604, 9680, 9936, 10000, 10092, 10108, 10164]

private theorem divisor_tests_1 : ∀ n ∈ divisorTestRows1, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows2 : List ℕ := [10192, 10240, 10368, 10580, 10640, 10648, 10816, 10952, 10976, 11180]

private theorem divisor_tests_2 : ∀ n ∈ divisorTestRows2, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows3 : List ℕ := [11236, 11352, 11532, 11552, 11560, 11616, 11648, 11664, 11900, 12100]

private theorem divisor_tests_3 : ∀ n ∈ divisorTestRows3, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows4 : List ℕ := [12160, 12168, 12288, 12376, 12500, 12544, 12696, 12716, 12740, 12800]

private theorem divisor_tests_4 : ∀ n ∈ divisorTestRows4, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows5 : List ℕ := [12996, 13068, 13248, 13328, 13448, 13456, 13720, 13824, 13872, 13888]

private theorem divisor_tests_5 : ∀ n ∈ divisorTestRows5, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows6 : List ℕ := [13924, 14256, 14336, 14352, 14440, 14792, 14812, 14884, 15376, 15488]

private theorem divisor_tests_6 : ∀ n ∈ divisorTestRows6, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows7 : List ℕ := [15500, 15552, 15872, 15972, 16000, 16100, 16184, 16224]

private theorem divisor_tests_7 : ∀ n ∈ divisorTestRows7, ruledOutByDivisors n := by decide +kernel

private def divisorTestRows : List ℕ :=
  divisorTestRows0 ++ divisorTestRows1 ++ divisorTestRows2 ++ divisorTestRows3 ++ divisorTestRows4 ++ divisorTestRows5 ++ divisorTestRows6 ++ divisorTestRows7

private theorem not_remaining_of_mem_divisorTestRows {n : ℕ} (h : n ∈ divisorTestRows) :
    ¬ remainingNonsolvable n := by
  apply not_remaining_of_divisor_tests
  simp only [divisorTestRows, List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact divisor_tests_0 n h
  · exact divisor_tests_1 n h
  · exact divisor_tests_2 n h
  · exact divisor_tests_3 n h
  · exact divisor_tests_4 n h
  · exact divisor_tests_5 n h
  · exact divisor_tests_6 n h
  · exact divisor_tests_7 n h

private theorem prime_rows_partition : ∀ n ∈ primeResidualList, Even n →
    n ∈ certifiedTransferOrders ∨ n ∈ excludedSylowOrders ∨ n ∈ smallSocleOrders ∨
    n ∈ eightSocleRows ∨ n ∈ crossSylowOrders ∨ n ∈ remainingNonsolvableOrders ∨ n ∈ divisorTestRows := by
  decide +kernel

/-- Every remaining nonsolvable term in the weighted comparison belongs to the explicit list. -/
theorem nonsolvableResidual_subset_remainingNonsolvableOrders :
    ((((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders) \ eightSocleRows) \ crossSylowOrders ⊆
      remainingNonsolvableOrders := by
  intro n hn
  obtain ⟨hn, hx⟩ := mem_sdiff.mp hn
  obtain ⟨hn, he⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hs⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hz⟩ := mem_sdiff.mp hn
  obtain ⟨hn, ht⟩ := mem_sdiff.mp hn
  obtain ⟨hr, hns⟩ := mem_filter.mp hn
  have hp := residual_subset_primeResidualOrders hr
  have hl : n ∈ primeResidualList := hp
  rcases prime_rows_partition n hl hns.1 with h | h | h | h | h | h | h
  · exact (ht h).elim
  · exact (hz h).elim
  · exact (hs h).elim
  · exact (he h).elim
  · exact (hx h).elim
  · exact h
  · exact (not_remaining_of_mem_divisorTestRows h hns).elim

theorem card_remainingNonsolvableOrders : remainingNonsolvableOrders.card = 87 := by decide +kernel

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvableResidual_subset_remainingNonsolvableOrders' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvableResidual_subset_remainingNonsolvableOrders
