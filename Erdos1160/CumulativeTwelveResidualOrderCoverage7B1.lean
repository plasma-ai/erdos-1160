module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3936 through 3967
-/

public section

namespace Erdos1160

private def block3Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 41, .prime 127, .prime 179, .prime 101,
    .prime 197, .prime 563, .prime 73, .prime 3943,
    .prime 29, .prime 263, .prime 1973, .prime 3947,
    .prime 47, .prime 359, .prime 79, .prime 439,
    .expanded 80, .prime 67, .prime 659, .prime 113,
    .prime 43, .prime 1319, .prime 1979, .prime 107,
    .listed, .prime 233, .prime 283, .prime 1321,
    .prime 991, .prime 61, .prime 661, .prime 3967]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock3 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3936 + (i : ℕ)) (block3Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7B1 (i : Fin 32)
    (hn : 3936 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3936 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock3 i)

end Erdos1160
