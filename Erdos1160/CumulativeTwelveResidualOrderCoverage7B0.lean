module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3904 through 3935
-/

public section

namespace Erdos1160

private def block2Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 61, .prime 71, .expanded 76, .prime 3907,
    .prime 977, .prime 1303, .prime 17, .prime 3911,
    .prime 163, .prime 43, .prime 103, .expanded 77,
    .prime 89, .prime 3917, .prime 653, .prime 3919,
    .simpleDivisor, .prime 1307, .prime 53, .prime 3923,
    .prime 109, .prime 157, .prime 151, .expanded 78,
    .prime 491, .prime 3929, .prime 131, .prime 3931,
    .prime 983, .expanded 79, .prime 281, .prime 787]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock2 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3904 + (i : ℕ)) (block2Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7B0 (i : Fin 32)
    (hn : 3904 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3904 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock2 i)

end Erdos1160
