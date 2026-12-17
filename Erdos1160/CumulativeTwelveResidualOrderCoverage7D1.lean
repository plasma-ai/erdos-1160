module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 4064 through 4095
-/

public section

namespace Erdos1160

private def block7Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.prime 127, .prime 271, .prime 107, .prime 83,
    .prime 113, .prime 313, .prime 37, .prime 59,
    .prime 509, .prime 4073, .prime 97, .prime 163,
    .prime 1019, .prime 151, .prime 2039, .prime 4079,
    .listed, .prime 53, .prime 157, .prime 1361,
    .prime 1021, .prime 43, .prime 227, .prime 67,
    .prime 73, .prime 47, .prime 409, .prime 4091,
    .expanded 87, .prime 4093, .prime 89, .solvable]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock7 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (4064 + (i : ℕ)) (block7Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7D1 (i : Fin 32)
    (hn : 4064 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    4064 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock7 i)

end Erdos1160
