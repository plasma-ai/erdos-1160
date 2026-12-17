module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3328 through 3583
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.expanded 48, .prime 3329, .prime 37, .prime 3331,
    .expanded 49, .prime 101, .prime 1667, .prime 29,
    .prime 139, .prime 71, .prime 1669, .prime 53,
    .prime 167, .prime 257, .prime 557, .prime 3343,
    .expanded 50, .prime 223, .prime 239, .prime 3347,
    .prime 31, .prime 197, .prime 67, .prime 1117,
    .prime 419, .prime 479, .prime 43, .prime 61,
    .prime 839, .prime 373, .prime 73, .prime 3359]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3328 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 3361, .normalPrimePower, .prime 59,
    .normalPrimePower, .prime 673, .twiceOdd, .prime 37,
    .prime 421, .prime 1123, .prime 337, .prime 3371,
    .prime 281, .prime 3373, .prime 241, .normalPrimePower,
    .prime 211, .prime 307, .prime 563, .prime 109,
    .normalPrimePower, .prime 23, .prime 89, .prime 199,
    .prime 47, .prime 677, .prime 1693, .prime 1129,
    .normalPrimePower, .prime 3389, .prime 113, .prime 3391]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3360 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 53, .fullIndex, .prime 1697, .prime 97,
    .prime 283, .prime 79, .prime 1699, .prime 103,
    .expanded 51, .prime 179, .twiceOdd, .prime 83,
    .prime 37, .prime 227, .prime 131, .prime 3407,
    .prime 71, .prime 487, .prime 31, .prime 379,
    .prime 853, .prime 3413, .prime 569, .prime 683,
    .prime 61, .prime 67, .prime 1709, .prime 263,
    .listed, .prime 311, .prime 59, .prime 163]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3392 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 107, .prime 137, .prime 571, .prime 149,
    .prime 857, .prime 127, .normalPrimePower, .prime 73,
    .listed, .prime 3433, .prime 101, .prime 229,
    .prime 859, .prime 491, .prime 191, .prime 181,
    .prime 43, .prime 37, .prime 1721, .prime 313,
    .listed, .prime 53, .prime 1723, .prime 383,
    .prime 431, .prime 3449, .prime 23, .prime 29,
    .prime 863, .prime 1151, .prime 157, .prime 691]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3424 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.order3456, .prime 3457, .prime 19, .prime 1153,
    .prime 173, .prime 3461, .prime 577, .prime 3463,
    .prime 433, .solvable, .prime 1733, .prime 3467,
    .normalPrimePower, .prime 3469, .prime 347, .prime 89,
    .prime 31, .prime 151, .prime 193, .prime 139,
    .prime 79, .prime 61, .prime 47, .prime 71,
    .twiceSixtyPrime, .normalPrimePower, .prime 1741, .prime 43,
    .prime 67, .prime 41, .prime 83, .prime 317]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3456 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 109, .prime 1163, .prime 349, .prime 3491,
    .prime 97, .prime 499, .prime 1747, .prime 233,
    .expanded 52, .prime 269, .prime 53, .prime 3499,
    .counted, .prime 389, .prime 103, .prime 113,
    .prime 73, .prime 701, .prime 1753, .prime 167,
    .prime 877, .prime 29, .twiceOdd, .prime 3511,
    .prime 439, .prime 1171, .prime 251, .prime 37,
    .prime 293, .prime 3517, .prime 1759, .expanded 53]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3488 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.fullIndex, .prime 503, .prime 587, .prime 271,
    .prime 881, .prime 47, .prime 43, .prime 3527,
    .listed, .prime 3529, .prime 353, .prime 107,
    .prime 883, .prime 3533, .prime 31, .prime 101,
    .expanded 54, .prime 131, .prime 61, .prime 3539,
    .fullIndex, .prime 3541, .expanded 55, .prime 1181,
    .prime 443, .prime 709, .prime 197, .prime 3547,
    .prime 887, .normalPrimePower, .prime 71, .prime 67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3520 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 37, .prime 17, .prime 1777, .prime 79,
    .prime 127, .prime 3557, .prime 593, .prime 3559,
    .prime 89, .prime 1187, .prime 137, .prime 509,
    .transfer, .prime 31, .prime 1783, .prime 41,
    .prime 223, .prime 83, .twiceOdd, .prime 3571,
    .prime 47, .prime 397, .prime 1787, .expanded 56,
    .prime 149, .prime 73, .prime 1789, .prime 1193,
    .prime 179, .prime 3581, .prime 199, .prime 3583]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3552 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (3328 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block5 (j : Fin 256)
    (hn : 3328 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3328 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 3328 + 32 * (q : ℕ) + (i : ℕ) = 3328 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
