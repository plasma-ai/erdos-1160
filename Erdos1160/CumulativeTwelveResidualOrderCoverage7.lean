module

public import Erdos1160.CumulativeTwelveResidualOrderCoverage7A
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7B0
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7B1
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7C0
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7C1
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7D0
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7D1

import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3840 through 4095
-/

public section

namespace Erdos1160

private theorem table_mem_from_pair {base : ℕ}
    (first : ∀ i : Fin 32, base + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders →
      base + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable)
    (second : ∀ i : Fin 32, base + 32 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders →
      base + 32 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable)
    (j : Fin 64) (hn : base + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    base + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  by_cases h : (j : ℕ) < 32
  · exact first ⟨j, h⟩ hn
  · let i : Fin 32 := ⟨(j : ℕ) - 32, by omega⟩
    have hj : base + 32 + (i : ℕ) = base + (j : ℕ) := by
      dsimp only [i]
      omega
    exact hj ▸ second i (hj.symm ▸ hn)

private theorem table_mem_in_quarter (q : Fin 4) (i : Fin 64)
    (h : 3840 + 64 * (q : ℕ) + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3840 + 64 * (q : ℕ) + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  fin_cases q
  · exact cumulativeTwelveRemainingOrderTable_mem_block7A i h
  · exact table_mem_from_pair cumulativeTwelveRemainingOrderTable_mem_block7B0
      cumulativeTwelveRemainingOrderTable_mem_block7B1 i h
  · exact table_mem_from_pair cumulativeTwelveRemainingOrderTable_mem_block7C0
      cumulativeTwelveRemainingOrderTable_mem_block7C1 i h
  · exact table_mem_from_pair cumulativeTwelveRemainingOrderTable_mem_block7D0
      cumulativeTwelveRemainingOrderTable_mem_block7D1 i h

theorem cumulativeTwelveRemainingOrderTable_mem_block7 (j : Fin 256)
    (hn : 3840 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3840 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 4 := ⟨(j : ℕ) / 64, by omega⟩
  let i : Fin 64 := ⟨(j : ℕ) % 64, Nat.mod_lt _ (by decide)⟩
  have heq : 3840 + 64 * (q : ℕ) + (i : ℕ) = 3840 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 64
    omega
  exact heq ▸ table_mem_in_quarter q i (heq.symm ▸ hn)

end Erdos1160
