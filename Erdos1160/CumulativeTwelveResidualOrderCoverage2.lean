module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 2560 through 2815
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.counted, .prime 197, .prime 61, .prime 233,
    .prime 641, .expanded 17, .prime 1283, .prime 151,
    .prime 107, .prime 367, .prime 257, .prime 857,
    .prime 643, .prime 83, .twiceOdd, .prime 103,
    .prime 23, .prime 859, .prime 1289, .prime 2579,
    .prime 43, .prime 89, .prime 1291, .prime 41,
    .prime 19, .prime 47, .prime 431, .prime 199,
    .prime 647, .prime 863, .prime 37, .prime 2591]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2560 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.solvable, .prime 2593, .prime 1297, .prime 173,
    .prime 59, .prime 53, .prime 433, .prime 113,
    .transfer, .normalPrimePower, .prime 1301, .prime 137,
    .prime 31, .prime 521, .prime 1303, .prime 79,
    .prime 163, .prime 2609, .twiceOdd, .prime 373,
    .prime 653, .prime 67, .prime 1307, .prime 523,
    .prime 109, .prime 2617, .fullIndex, .prime 97,
    .prime 131, .prime 2621, .prime 23, .prime 61]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2592 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 41, .transfer, .prime 101, .prime 71,
    .prime 73, .prime 239, .prime 263, .prime 877,
    .prime 47, .prime 2633, .prime 439, .prime 31,
    .prime 659, .prime 293, .prime 1319, .prime 29,
    .smallSylowImage, .prime 139, .prime 1321, .prime 881,
    .prime 661, .expanded 18, .normalPrimePower, .prime 2647,
    .prime 331, .prime 883, .prime 53, .prime 241,
    .expanded 19, .prime 379, .prime 1327, .prime 59]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2624 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 83, .prime 2657, .prime 443, .prime 2659,
    .transfer, .prime 887, .normalPrimePower, .prime 2663,
    .prime 37, .prime 41, .prime 43, .prime 127,
    .prime 29, .prime 157, .prime 89, .prime 2671,
    .prime 167, .normalPrimePower, .prime 191, .prime 107,
    .prime 223, .prime 2677, .prime 103, .prime 47,
    .prime 67, .prime 383, .prime 149, .prime 2683,
    .prime 61, .prime 179, .prime 79, .prime 2687]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2656 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.further, .prime 2689, .prime 269, .prime 23,
    .prime 673, .prime 2693, .prime 449, .expanded 20,
    .prime 337, .prime 31, .prime 71, .prime 2699,
    .listed, .prime 73, .prime 193, .prime 53,
    .normalPrimePower, .prime 541, .prime 41, .prime 2707,
    .prime 677, .prime 43, .prime 271, .prime 2711,
    .prime 113, .prime 2713, .prime 59, .prime 181,
    .prime 97, .expanded 21, .prime 151, .prime 2719]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2688 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 17, .prime 907, .prime 1361, .prime 389,
    .prime 227, .prime 109, .prime 47, .prime 101,
    .prime 31, .prime 2729, .twiceOdd, .prime 2731,
    .prime 683, .prime 911, .prime 1367, .prime 547,
    .expanded 22, .prime 23, .normalPrimePower, .prime 83,
    .prime 137, .prime 2741, .prime 457, .prime 211,
    .solvable, .prime 61, .prime 1373, .prime 67,
    .prime 229, .prime 2749, .expanded 23, .prime 131]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2720 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 43, .prime 2753, .twiceOdd, .prime 29,
    .prime 53, .prime 919, .prime 197, .prime 89,
    .sylowKernel, .prime 251, .prime 1381, .prime 307,
    .prime 691, .prime 79, .prime 461, .prime 2767,
    .prime 173, .prime 71, .prime 277, .prime 163,
    .transfer, .prime 59, .prime 73, .fullIndex,
    .prime 347, .prime 2777, .prime 463, .prime 397,
    .prime 139, .prime 103, .prime 107, .prime 23]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2752 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 29, .prime 557, .prime 199, .prime 929,
    .prime 41, .prime 2789, .prime 31, .prime 2791,
    .prime 349, .prime 19, .prime 127, .prime 43,
    .prime 233, .prime 2797, .prime 1399, .prime 311,
    .listed, .prime 2801, .prime 467, .prime 2803,
    .prime 701, .expanded 24, .prime 61, .prime 401,
    .listed, .normalPrimePower, .prime 281, .prime 937,
    .expanded 25, .prime 97, .prime 67, .prime 563]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2784 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (2560 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block2 (j : Fin 256)
    (hn : 2560 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    2560 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 2560 + 32 * (q : ℕ) + (i : ℕ) = 2560 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
