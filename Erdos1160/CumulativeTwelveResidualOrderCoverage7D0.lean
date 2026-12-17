module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 4032 through 4063
-/

public section

namespace Erdos1160

private def block6Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.listed, .prime 109, .prime 2017, .prime 269,
    .prime 1009, .prime 367, .prime 673, .prime 577,
    .prime 101, .prime 449, .prime 47, .prime 311,
    .prime 337, .prime 809, .expanded 85, .prime 71,
    .expanded 86, .prime 4049, .twiceOdd, .prime 4051,
    .prime 1013, .prime 193, .prime 2027, .prime 811,
    .normalPrimePower, .prime 4057, .prime 2029, .prime 41,
    .prime 29, .prime 131, .prime 677, .prime 239]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock6 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (4032 + (i : ℕ)) (block6Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7D0 (i : Fin 32)
    (hn : 4032 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    4032 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock6 i)

end Erdos1160
