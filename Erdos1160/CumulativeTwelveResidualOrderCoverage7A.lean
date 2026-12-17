module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3840 through 3903
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.order3840, .prime 167, .prime 113, .prime 61,
    .normalPrimePower, .prime 769, .prime 641, .prime 3847,
    .prime 37, .prime 1283, .expanded 72, .prime 3851,
    .prime 107, .prime 3853, .prime 47, .prime 257,
    .prime 241, .expanded 73, .prime 643, .prime 227,
    .prime 193, .expanded 74, .prime 1931, .prime 3863,
    .sylowKernel, .prime 773, .prime 1933, .prime 1289,
    .prime 967, .prime 73, .prime 43, .prime 79]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3840 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.normalPrimePower, .prime 1291, .prime 149, .fullIndex,
    .expanded 75, .prime 3877, .prime 277, .prime 431,
    .prime 97, .prime 3881, .prime 647, .prime 353,
    .prime 971, .prime 37, .prime 67, .prime 23,
    .solvable, .prime 3889, .prime 389, .prime 1297,
    .prime 139, .prime 229, .prime 59, .prime 41,
    .prime 487, .prime 433, .prime 1949, .prime 557,
    .fullIndex, .prime 83, .prime 1951, .prime 1301]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3872 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 2) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (3840 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block7A (j : Fin 64)
    (hn : 3840 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3840 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 2 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 3840 + 32 * (q : ℕ) + (i : ℕ) = 3840 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
