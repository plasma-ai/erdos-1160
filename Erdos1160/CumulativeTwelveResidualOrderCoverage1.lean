module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 2304 through 2559
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.order2304, .prime 461, .prime 1153, .prime 769,
    .prime 577, .prime 2309, .fullIndex, .prime 2311,
    .normalPrimePower, .prime 257, .prime 89, .prime 463,
    .prime 193, .prime 331, .prime 61, .prime 773,
    .prime 29, .prime 211, .prime 43, .prime 101,
    .prime 83, .prime 31, .prime 1163, .prime 179,
    .prime 97, .prime 137, .prime 233, .prime 37,
    .prime 53, .prime 2333, .prime 389, .prime 467]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2304 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 73, .prime 41, .prime 167, .prime 2339,
    .expanded 9, .prime 2341, .prime 1171, .prime 71,
    .prime 293, .prime 67, .prime 23, .prime 2347,
    .prime 587, .prime 29, .prime 47, .prime 2351,
    .listed, .prime 181, .prime 107, .prime 157,
    .prime 31, .prime 2357, .prime 131, .prime 337,
    .prime 59, .prime 787, .prime 1181, .prime 139,
    .prime 197, .prime 43, .twiceOdd, .prime 263]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2336 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 37, .prime 103, .prime 79, .prime 2371,
    .prime 593, .prime 113, .prime 1187, .prime 19,
    .simpleDivisor, .prime 2377, .prime 41, .prime 61,
    .fullIndex, .prime 2381, .prime 397, .prime 2383,
    .prime 149, .prime 53, .prime 1193, .prime 31,
    .prime 199, .prime 2389, .prime 239, .prime 797,
    .prime 23, .prime 2393, .prime 19, .prime 479,
    .prime 599, .prime 47, .prime 109, .prime 2399]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2368 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .normalPrimePower, .prime 1201, .prime 89,
    .prime 601, .prime 37, .prime 401, .prime 83,
    .prime 43, .prime 73, .prime 241, .prime 2411,
    .prime 67, .prime 127, .prime 71, .prime 23,
    .prime 151, .prime 2417, .prime 31, .prime 59,
    .normalPrimePower, .prime 269, .prime 173, .prime 2423,
    .prime 101, .prime 97, .prime 1213, .prime 809,
    .prime 607, .prime 347, .twiceOdd, .expanded 10]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2400 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 19, .prime 811, .prime 1217, .prime 487,
    .prime 29, .prime 2437, .prime 53, .prime 271,
    .prime 61, .prime 2441, .prime 37, .prime 349,
    .prime 47, .prime 163, .prime 1223, .prime 2447,
    .listed, .prime 79, .normalPrimePower, .prime 43,
    .prime 613, .prime 223, .prime 409, .prime 491,
    .prime 307, .fullIndex, .prime 1229, .prime 2459,
    .prime 41, .prime 107, .prime 1231, .prime 821]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2432 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 29, .prime 137, .prime 2467,
    .prime 617, .prime 823, .expanded 11, .prime 353,
    .prime 103, .prime 2473, .prime 1237, .solvable,
    .prime 619, .prime 2477, .prime 59, .prime 67,
    .prime 31, .prime 827, .prime 73, .prime 191,
    .prime 23, .prime 71, .prime 113, .prime 829,
    .prime 311, .prime 131, .prime 83, .prime 53,
    .prime 89, .prime 277, .prime 43, .prime 499]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2464 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.expanded 12, .prime 227, .prime 1249, .prime 17,
    .normalPrimePower, .prime 61, .prime 139, .prime 2503,
    .prime 313, .prime 167, .prime 179, .prime 109,
    .expanded 13, .prime 193, .prime 251, .prime 31,
    .prime 157, .prime 359, .prime 419, .prime 503,
    .prime 37, .prime 839, .prime 1259, .prime 229,
    .listed, .prime 2521, .prime 97, .normalPrimePower,
    .prime 631, .prime 101, .prime 421, .expanded 14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2496 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 79, .prime 281, .prime 23, .prime 2531,
    .prime 211, .prime 149, .prime 181, .expanded 15,
    .prime 317, .prime 59, .prime 47, .prime 2539,
    .prime 127, .expanded 16, .prime 41, .prime 2543,
    .prime 53, .prime 509, .prime 67, .prime 283,
    .normalPrimePower, .prime 2549, .prime 17, .prime 2551,
    .fullIndex, .prime 37, .prime 1277, .prime 73,
    .prime 71, .prime 2557, .prime 1279, .prime 853]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (2528 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (2304 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block1 (j : Fin 256)
    (hn : 2304 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    2304 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 2304 + 32 * (q : ℕ) + (i : ℕ) = 2304 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
