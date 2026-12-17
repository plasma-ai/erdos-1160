module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 2048 through 2303
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.beforeUpper, .prime 683, .prime 41, .prime 293,
    .prime 19, .prime 2053, .prime 79, .prime 137,
    .prime 257, .prime 17, .normalPrimePower, .prime 71,
    .prime 103, .prime 229, .prime 1031, .prime 2063,
    .prime 43, .prime 59, .prime 1033, .prime 53,
    .prime 47, .prime 2069, .prime 23, .prime 109,
    .prime 37, .prime 691, .prime 61, .prime 83,
    .prime 173, .prime 67, .prime 1039, .expanded 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2048 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 2081, .prime 347, .prime 2083,
    .prime 521, .prime 139, .prime 149, .prime 2087,
    .prime 29, .prime 2089, .prime 19, .prime 41,
    .prime 523, .prime 23, .prime 349, .prime 419,
    .prime 131, .prime 233, .prime 1049, .prime 2099,
    .listed, .prime 191, .prime 1051, .prime 701,
    .prime 263, .prime 421, .twiceOdd, .prime 43,
    .prime 31, .prime 37, .prime 211, .prime 2111]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2080 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.simpleDivisor, .prime 2113, .prime 151, .prime 47,
    .normalPrimePower, .prime 73, .prime 353, .prime 163,
    .prime 53, .prime 101, .prime 1061, .prime 193,
    .prime 59, .prime 17, .prime 1063, .prime 709,
    .prime 19, .prime 2129, .prime 71, .prime 2131,
    .prime 41, .prime 79, .prime 97, .prime 61,
    .prime 89, .prime 2137, .prime 1069, .prime 31,
    .prime 107, .prime 2141, .expanded 1, .prime 2143]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2112 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 67, .expanded 2, .prime 37, .prime 113,
    .prime 179, .prime 307, .prime 43, .prime 239,
    .prime 269, .prime 2153, .prime 359, .prime 431,
    .expanded 3, .prime 719, .prime 83, .prime 127,
    .listed, .prime 2161, .prime 47, .prime 103,
    .prime 541, .prime 433, .normalPrimePower, .prime 197,
    .prime 271, .prime 241, .prime 31, .prime 167,
    .prime 181, .prime 53, .prime 1087, .prime 29]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2144 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 17, .prime 311, .normalPrimePower, .prime 2179,
    .prime 109, .prime 727, .prime 1091, .prime 59,
    .listed, .prime 23, .prime 1093, .counted,
    .prime 547, .prime 199, .prime 73, .prime 313,
    .prime 137, .prime 43, .prime 1097, .prime 439,
    .prime 61, .normalPrimePower, .prime 157, .prime 733,
    .listed, .prime 71, .prime 367, .prime 2203,
    .prime 29, .solvable, .prime 1103, .prime 2207]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2176 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.simpleDivisor, .normalPrimePower, .expanded 4, .prime 67,
    .prime 79, .prime 2213, .prime 41, .prime 443,
    .prime 277, .prime 739, .prime 1109, .prime 317,
    .prime 37, .prime 2221, .prime 101, .expanded 5,
    .prime 139, .prime 89, .prime 53, .prime 131,
    .prime 557, .prime 743, .prime 223, .prime 97,
    .prime 31, .prime 29, .prime 1117, .prime 149,
    .prime 43, .prime 2237, .prime 373, .prime 2239]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2208 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.simpleDivisor, .prime 83, .prime 59, .prime 2243,
    .expanded 6, .prime 449, .prime 1123, .prime 107,
    .prime 281, .prime 173, .twiceOdd, .prime 2251,
    .prime 563, .prime 751, .prime 23, .prime 41,
    .fullIndex, .prime 61, .prime 1129, .prime 251,
    .prime 113, .prime 19, .prime 29, .prime 73,
    .prime 283, .prime 151, .prime 103, .prime 2267,
    .listed, .prime 2269, .prime 227, .prime 757]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2240 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 71, .prime 2273, .prime 379, .prime 13,
    .prime 569, .prime 23, .prime 67, .prime 53,
    .twiceSixtyPrime, .prime 2281, .prime 163, .prime 761,
    .prime 571, .prime 457, .prime 127, .prime 2287,
    .expanded 7, .prime 109, .prime 229, .prime 79,
    .prime 191, .prime 2293, .prime 37, .expanded 8,
    .prime 41, .prime 2297, .prime 383, .prime 19,
    .prime 23, .prime 59, .prime 1151, .prime 47]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2272 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (2048 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block0 (j : Fin 256)
    (hn : 2048 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    2048 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 2048 + 32 * (q : ℕ) + (i : ℕ) = 2048 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
