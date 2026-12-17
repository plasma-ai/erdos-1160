module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3072 through 3327
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.order3072, .prime 439, .prime 53, .prime 41,
    .prime 769, .prime 181, .prime 19, .prime 3079,
    .sylowKernel, .prime 79, .prime 67, .prime 3083,
    .prime 257, .prime 617, .prime 1543, .normalPrimePower,
    .prime 193, .prime 3089, .prime 103, .prime 281,
    .prime 773, .prime 1031, .prime 17, .prime 619,
    .prime 43, .prime 163, .prime 1549, .prime 1033,
    .prime 31, .prime 443, .prime 47, .prime 107]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3072 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 97, .expanded 36, .prime 1553, .prime 239,
    .prime 37, .prime 3109, .prime 311, .prime 61,
    .prime 389, .prime 283, .prime 173, .prime 89,
    .prime 41, .prime 1039, .prime 1559, .prime 3119,
    .listed, .prime 3121, .prime 223, .prime 347,
    .prime 71, .normalPrimePower, .prime 521, .prime 59,
    .prime 23, .prime 149, .prime 313, .prime 101,
    .prime 29, .prime 241, .prime 1567, .expanded 37]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3104 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.solvable, .prime 3137, .prime 523, .prime 73,
    .prime 157, .prime 349, .prime 1571, .prime 449,
    .prime 131, .prime 37, .expanded 38, .prime 1049,
    .prime 787, .prime 67, .twiceOdd, .prime 137,
    .prime 197, .prime 1051, .prime 83, .prime 631,
    .prime 263, .prime 41, .prime 1579, .solvable,
    .prime 79, .prime 109, .prime 31, .prime 3163,
    .prime 113, .prime 211, .prime 1583, .prime 3167]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3136 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 3169, .prime 317, .prime 151,
    .prime 61, .prime 167, .normalPrimePower, .prime 127,
    .prime 397, .prime 353, .prime 227, .prime 11,
    .prime 53, .prime 3181, .prime 43, .prime 1061,
    .prime 199, .expanded 39, .prime 59, .prime 3187,
    .prime 797, .prime 1063, .prime 29, .prime 3191,
    .expanded 40, .prime 103, .prime 1597, .prime 71,
    .prime 47, .prime 139, .prime 41, .prime 457]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3168 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.further, .prime 97, .prime 1601, .prime 3203,
    .prime 89, .prime 641, .prime 229, .prime 1069,
    .prime 401, .prime 3209, .prime 107, .prime 19,
    .prime 73, .expanded 41, .prime 1607, .prime 643,
    .prime 67, .prime 3217, .prime 1609, .prime 37,
    .transfer, .prime 3221, .prime 179, .prime 293,
    .prime 31, .prime 43, .prime 1613, .prime 461,
    .prime 269, .prime 3229, .expanded 42, .prime 359]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3200 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 101, .prime 61, .expanded 43, .prime 647,
    .prime 809, .prime 83, .prime 1619, .prime 79,
    .listed, .prime 463, .prime 1621, .prime 47,
    .prime 811, .prime 59, .prime 541, .prime 191,
    .prime 29, .normalPrimePower, .expanded 44, .prime 3251,
    .prime 271, .prime 3253, .prime 1627, .prime 31,
    .prime 37, .prime 3257, .prime 181, .prime 3259,
    .prime 163, .prime 1087, .prime 233, .prime 251]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3232 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.expanded 45, .prime 653, .prime 71, .normalPrimePower,
    .prime 43, .prime 467, .prime 109, .prime 3271,
    .prime 409, .prime 1091, .prime 1637, .prime 131,
    .smallSylowImage, .prime 113, .prime 149, .prime 1093,
    .prime 41, .prime 193, .prime 547, .prime 67,
    .prime 821, .prime 73, .prime 53, .prime 173,
    .prime 137, .expanded 46, .prime 47, .prime 1097,
    .prime 823, .prime 89, .prime 61, .prime 659]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3264 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 103, .prime 157, .prime 97, .prime 3299,
    .listed, .prime 3301, .prime 127, .prime 367,
    .prime 59, .prime 661, .prime 29, .prime 3307,
    .prime 827, .prime 1103, .prime 331, .prime 43,
    .simpleDivisor, .prime 3313, .prime 1657, .expanded 47,
    .prime 829, .prime 107, .prime 79, .prime 3319,
    .prime 83, .prime 41, .prime 151, .prime 3323,
    .prime 277, .prime 19, .prime 1663, .prime 1109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3296 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (3072 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block4 (j : Fin 256)
    (hn : 3072 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3072 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 3072 + 32 * (q : ℕ) + (i : ℕ) = 3072 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
