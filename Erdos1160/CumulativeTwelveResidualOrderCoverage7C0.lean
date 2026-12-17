module

public import Erdos1160.CumulativeTwelveResidualOrderWitness

import all Erdos1160.CumulativeTwelveResidualOrderWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Remaining exponent-twelve orders from 3968 through 3999
-/

public section

namespace Erdos1160

private def block4Witness : Fin 32 → TwelveOrderWitnessCode :=
  ![.further, .normalPrimePower, .prime 397, .expanded 81,
    .prime 331, .prime 137, .prime 1987, .prime 53,
    .prime 71, .prime 97, .expanded 82, .prime 173,
    .prime 199, .prime 1327, .prime 181, .prime 569,
    .prime 83, .prime 797, .prime 1993, .prime 443,
    .prime 997, .prime 3989, .fullIndex, .prime 307,
    .prime 499, .normalPrimePower, .prime 1997, .prime 47,
    .prime 37, .prime 571, .prime 1999, .prime 43]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedBlock4 : ∀ i : Fin 32,
    TwelveOrderWitnessValid (3968 + (i : ℕ)) (block4Witness i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cumulativeTwelveRemainingOrderTable_mem_block7C0 (i : Fin 32)
    (hn : 3968 + (i : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    3968 + (i : ℕ) ∈ cumulativeTwelveRemainingOrderTable :=
  cumulativeTwelveRemainingOrderTable_mem_of_witness hn (checkedBlock4 i)

end Erdos1160
