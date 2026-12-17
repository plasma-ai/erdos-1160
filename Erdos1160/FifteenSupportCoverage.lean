module

public import Erdos1160.FifteenSupportBlock0
public import Erdos1160.FifteenSupportBlock1
public import Erdos1160.FifteenSupportBlock2
public import Erdos1160.FifteenSupportBlock3
public import Erdos1160.FifteenSupportBlock4
public import Erdos1160.FifteenSupportBlock5
public import Erdos1160.FifteenSupportBlock6
public import Erdos1160.FifteenSupportBlock7
public import Erdos1160.FifteenSupportBlock8
public import Erdos1160.FifteenSupportBlock9
public import Erdos1160.FifteenSupportBlock10
public import Erdos1160.FifteenSupportBlock11
public import Erdos1160.FifteenSupportBlock12
public import Erdos1160.FifteenSupportBlock13
public import Erdos1160.FifteenSupportBlock14
public import Erdos1160.FifteenSupportBlock15

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

/-- Only the listed orders can contribute to the exponent-fifteen structural remainder. -/
theorem remainder_eq_zero_of_not_mem_fifteenCandidates {n : ℕ} (hn : n ∈ dyadicOpenHalf 13)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  change 16385 ≤ n at hl
  change n < 32768 at hu
  by_cases h0 : n < 17409
  · exact fifteen_support_block_0 (by omega) h0 hs
  by_cases h1 : n < 18433
  · exact fifteen_support_block_1 (by omega) h1 hs
  by_cases h2 : n < 19457
  · exact fifteen_support_block_2 (by omega) h2 hs
  by_cases h3 : n < 20481
  · exact fifteen_support_block_3 (by omega) h3 hs
  by_cases h4 : n < 21505
  · exact fifteen_support_block_4 (by omega) h4 hs
  by_cases h5 : n < 22529
  · exact fifteen_support_block_5 (by omega) h5 hs
  by_cases h6 : n < 23553
  · exact fifteen_support_block_6 (by omega) h6 hs
  by_cases h7 : n < 24577
  · exact fifteen_support_block_7 (by omega) h7 hs
  by_cases h8 : n < 25601
  · exact fifteen_support_block_8 (by omega) h8 hs
  by_cases h9 : n < 26625
  · exact fifteen_support_block_9 (by omega) h9 hs
  by_cases h10 : n < 27649
  · exact fifteen_support_block_10 (by omega) h10 hs
  by_cases h11 : n < 28673
  · exact fifteen_support_block_11 (by omega) h11 hs
  by_cases h12 : n < 29697
  · exact fifteen_support_block_12 (by omega) h12 hs
  by_cases h13 : n < 30721
  · exact fifteen_support_block_13 (by omega) h13 hs
  by_cases h14 : n < 31745
  · exact fifteen_support_block_14 (by omega) h14 hs
  exact fifteen_support_block_15 (by omega) hu hs

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.remainder_eq_zero_of_not_mem_fifteenCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.remainder_eq_zero_of_not_mem_fifteenCandidates
