module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 4000 through 4031
-/

public section

namespace Erdos1160

private def block5Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.solvable, .prime 4001, .expanded 83, .prime 4003,
    .fullIndex, .prime 89, .prime 2003, .prime 4007,
    .prime 167, .prime 211, .prime 401, .prime 191,
    .prime 59, .prime 4013, .prime 223, .prime 73,
    .prime 251, .prime 103, .prime 41, .prime 4019,
    .prime 67, .prime 4021, .prime 2011, .prime 149,
    .prime 503, .prime 23, .prime 61, .prime 4027,
    .prime 53, .prime 79, .expanded 84, .prime 139]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock5 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (4000 + (i : ℕ)) (block5Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7C1 (i : Fin 32)
    (hn : 4000 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    4000 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock5 i)

end Erdos1160
