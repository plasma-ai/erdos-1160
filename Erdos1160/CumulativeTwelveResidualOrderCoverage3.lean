module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 2816 through 3071
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.expanded 26, .prime 313, .prime 1409, .prime 2819,
    .prime 47, .prime 31, .prime 83, .prime 941,
    .prime 353, .prime 113, .prime 157, .prime 257,
    .prime 101, .prime 41, .prime 283, .prime 149,
    .prime 59, .prime 2833, .prime 109, .transfer,
    .prime 709, .prime 2837, .prime 43, .prime 167,
    .prime 71, .prime 947, .prime 29, .prime 2843,
    .prime 79, .prime 569, .prime 1423, .prime 73]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2816 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 89, .prime 37, .prime 19, .prime 2851,
    .prime 31, .prime 317, .prime 1427, .prime 571,
    .expanded 27, .prime 2857, .prime 1429, .prime 953,
    .expanded 28, .prime 2861, .fullIndex, .prime 409,
    .prime 179, .prime 191, .prime 1433, .prime 61,
    .prime 239, .prime 151, .prime 41, .prime 29,
    .prime 359, .prime 17, .prime 479, .prime 23,
    .prime 719, .prime 137, .prime 1439, .prime 2879]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2848 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 67, .prime 131, .normalPrimePower,
    .prime 103, .prime 577, .prime 37, .prime 2887,
    .normalPrimePower, .prime 107, .expanded 29, .prime 59,
    .prime 241, .prime 263, .prime 1447, .prime 193,
    .prime 181, .prime 2897, .prime 23, .prime 223,
    .prime 29, .prime 967, .prime 1451, .prime 2903,
    .simpleDivisor, .prime 83, .prime 1453, .fullIndex,
    .prime 727, .prime 2909, .prime 97, .prime 71]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2880 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.simpleDivisor, .prime 971, .prime 47, .prime 53,
    .solvable, .prime 2917, .prime 1459, .prime 139,
    .prime 73, .prime 127, .prime 487, .prime 79,
    .prime 43, .expanded 30, .twiceOdd, .prime 2927,
    .prime 61, .prime 101, .prime 293, .prime 977,
    .prime 733, .prime 419, .prime 163, .prime 587,
    .prime 367, .prime 89, .prime 113, .prime 2939,
    .listed, .prime 173, .prime 1471, .prime 109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2912 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 23, .prime 31, .prime 491, .prime 421,
    .prime 67, .prime 983, .prime 59, .prime 227,
    .prime 41, .prime 2953, .prime 211, .prime 197,
    .prime 739, .prime 2957, .prime 29, .prime 269,
    .prime 37, .prime 47, .prime 1481, .prime 2963,
    .expanded 31, .prime 593, .prime 1483, .prime 43,
    .prime 53, .prime 2969, .twiceOdd, .prime 2971,
    .prime 743, .prime 991, .prime 1487, .normalPrimePower]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2944 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 229, .prime 1489, .prime 331,
    .prime 149, .prime 271, .prime 71, .prime 157,
    .prime 373, .prime 199, .prime 1493, .prime 103,
    .prime 83, .prime 61, .prime 13, .prime 997,
    .expanded 32, .prime 73, .prime 499, .prime 599,
    .prime 107, .prime 37, .prime 1499, .prime 2999,
    .listed, .prime 3001, .prime 79, .expanded 33,
    .prime 751, .prime 601, .prime 167, .prime 97]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2976 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 47, .prime 59, .prime 43, .prime 3011,
    .prime 251, .prime 131, .prime 137, .prime 67,
    .prime 29, .prime 431, .prime 503, .prime 3019,
    .prime 151, .prime 53, .prime 1511, .prime 3023,
    .listed, .normalPrimePower, .prime 89, .prime 1009,
    .prime 757, .prime 233, .prime 101, .prime 433,
    .prime 379, .prime 337, .prime 41, .prime 607,
    .expanded 34, .prime 3037, .prime 31, .prime 1013]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3008 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.smallSylowImage, .prime 3041, .normalPrimePower, .prime 179,
    .prime 761, .prime 29, .prime 1523, .prime 277,
    .prime 127, .prime 3049, .prime 61, .prime 113,
    .prime 109, .prime 71, .prime 509, .prime 47,
    .prime 191, .prime 1019, .prime 139, .expanded 35,
    .sylowKernel, .prime 3061, .prime 1531, .prime 1021,
    .prime 383, .prime 613, .prime 73, .prime 3067,
    .prime 59, .prime 31, .prime 307, .prime 83]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3040 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (2816 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block3 (j : Fin 256)
    (hn : 2816 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    2816 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 2816 + 32 * (q : ℕ) + (i : ℕ) = 2816 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
