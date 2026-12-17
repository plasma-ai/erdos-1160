module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3584 through 3839
-/

public section

namespace Erdos1160

private def block0Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.order3584, .prime 239, .prime 163, .prime 211,
    .expanded 57, .prime 97, .prime 359, .expanded 58,
    .prime 449, .prime 3593, .prime 599, .prime 719,
    .prime 31, .prime 109, .prime 257, .prime 61,
    .listed, .prime 277, .prime 1801, .prime 1201,
    .prime 53, .prime 103, .prime 601, .prime 3607,
    .prime 41, .prime 401, .normalPrimePower, .prime 157,
    .prime 43, .prime 3613, .prime 139, .prime 241]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock0 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3584 + (i : ℕ)) (block0Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block1Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 113, .prime 3617, .prime 67, .prime 47,
    .prime 181, .prime 71, .prime 1811, .prime 3623,
    .prime 151, .prime 29, .prime 37, .prime 31,
    .prime 907, .prime 191, .normalPrimePower, .prime 3631,
    .prime 227, .prime 173, .prime 79, .prime 727,
    .prime 101, .prime 3637, .prime 107, .prime 1213,
    .simpleDivisor, .prime 331, .prime 607, .prime 3643,
    .prime 911, .normalPrimePower, .prime 1823, .prime 521]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock1 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3616 + (i : ℕ)) (block1Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 89, .prime 73, .prime 1217,
    .prime 83, .prime 281, .prime 29, .prime 43,
    .prime 457, .prime 53, .prime 59, .prime 3659,
    .prime 61, .prime 523, .prime 1831, .prime 37,
    .prime 229, .prime 733, .prime 47, .prime 193,
    .prime 131, .prime 1223, .prime 367, .prime 3671,
    .smallSylowImage, .prime 3673, .prime 167, .solvable,
    .prime 919, .prime 3677, .prime 613, .prime 283]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3648 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 23, .prime 409, .prime 263, .prime 127,
    .prime 307, .prime 67, .prime 97, .prime 1229,
    .prime 461, .prime 31, .prime 41, .prime 3691,
    .prime 71, .prime 1231, .prime 1847, .prime 739,
    .listed, .prime 3697, .normalPrimePower, .prime 137,
    .prime 37, .prime 3701, .prime 617, .expanded 59,
    .prime 463, .expanded 60, .prime 109, .prime 337,
    .prime 103, .prime 3709, .prime 53, .prime 1237]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3680 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 29, .prime 79, .prime 619, .prime 743,
    .prime 929, .prime 59, .expanded 61, .prime 3719,
    .prime 31, .normalPrimePower, .prime 1861, .prime 73,
    .expanded 62, .prime 149, .fullIndex, .prime 3727,
    .prime 233, .prime 113, .prime 373, .prime 41,
    .prime 311, .prime 3733, .prime 1867, .prime 83,
    .prime 467, .prime 101, .prime 89, .prime 3739,
    .expanded 63, .expanded 64, .prime 1871, .prime 197]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3712 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 107, .prime 1873, .prime 1249,
    .prime 937, .prime 163, .twiceOdd, .prime 31,
    .prime 67, .prime 139, .prime 1877, .prime 751,
    .prime 313, .prime 13, .prime 1879, .prime 179,
    .prime 47, .prime 3761, .expanded 65, .prime 71,
    .prime 941, .prime 251, .prime 269, .prime 3767,
    .prime 157, .prime 3769, .expanded 66, .prime 419,
    .prime 41, .prime 11, .prime 37, .prime 151]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3744 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 59, .prime 1259, .prime 1889, .prime 3779,
    .listed, .prime 199, .prime 31, .prime 97,
    .expanded 67, .prime 757, .prime 631, .prime 541,
    .prime 947, .prime 421, .prime 379, .prime 223,
    .prime 79, .prime 3793, .prime 271, .expanded 68,
    .prime 73, .prime 3797, .prime 211, .prime 131,
    .smallSylowImage, .prime 181, .prime 1901, .prime 3803,
    .prime 317, .prime 761, .prime 173, .prime 47]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3776 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.expanded 69, .prime 293, .prime 127, .prime 103,
    .prime 953, .prime 41, .prime 1907, .prime 109,
    .prime 53, .prime 347, .prime 83, .prime 67,
    .prime 191, .prime 3821, .twiceOdd, .prime 3823,
    .prime 239, .expanded 70, .prime 1913, .prime 89,
    .expanded 71, .prime 547, .prime 383, .prime 1277,
    .prime 479, .prime 3833, .prime 71, .prime 59,
    .prime 137, .prime 1279, .prime 101, .prime 349]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3808 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedShard (q : Fin 8) (i : Fin 32) :
    ∃ code, TwelveOrderWitnessValid (3584 + 32 * (q : ℕ) + (i : ℕ)) code := by
  fin_cases q
  · exact ⟨block0Witness i, checkedBlock0 i⟩
  · exact ⟨block1Witness i, checkedBlock1 i⟩
  · exact ⟨block2Witness i, checkedBlock2 i⟩
  · exact ⟨block3Witness i, checkedBlock3 i⟩
  · exact ⟨block4Witness i, checkedBlock4 i⟩
  · exact ⟨block5Witness i, checkedBlock5 i⟩
  · exact ⟨block6Witness i, checkedBlock6 i⟩
  · exact ⟨block7Witness i, checkedBlock7 i⟩

theorem cumulativeTwelveRemainingOrderTable_mem_block6 (j : Fin 256)
    (hn : 3584 + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3584 + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  let q : Fin 8 := ⟨(j : ℕ) / 32, by omega⟩
  let i : Fin 32 := ⟨(j : ℕ) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 3584 + 32 * (q : ℕ) + (i : ℕ) = 3584 + (j : ℕ) := by
    dsimp only [q, i]
    have hmod := Nat.mod_add_div (j : ℕ) 32
    omega
  obtain ⟨code, hcode⟩ := checkedShard q i
  rw [heq] at hcode
  exact cumulativeTwelveRemainingOrderTable_mem_of_witness hn hcode

end Erdos1160
