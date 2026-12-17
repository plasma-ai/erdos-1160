module

public import Erdos1160.SeedFourteenPrimeResidualBlock0
public import Erdos1160.SeedFourteenPrimeResidualBlock1
public import Erdos1160.SeedFourteenPrimeResidualBlock2
public import Erdos1160.SeedFourteenPrimeResidualBlock3

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

theorem residual_subset_primeResidualOrders : residual ⊆ primeResidualOrders := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 8193 16384 from (mem_filter.mp hn).1)
  by_cases h0 : n < 10241
  · exact prime_residual_block_0 hn (by omega) h0
  by_cases h1 : n < 12289
  · exact prime_residual_block_1 hn (by omega) h1
  by_cases h2 : n < 14337
  · exact prime_residual_block_2 hn (by omega) h2
  exact prime_residual_block_3 hn (by omega) hu

end Erdos1160.SeedFourteen
