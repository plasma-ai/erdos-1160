module

public import Erdos1160.OrderSixtyFourColumns

import Mathlib.Tactic.FinCases

/-!
# Echelon checks for the order-sixty-four charts

Each packed derivation uses an associativity equation from the numbered
quotient table and previously checked rows.
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
/-- The echelon certificate checks against the actual quotient multiplication and words. -/
theorem order64Checked (i : Fin 90) :
    BinaryEchelon.check (order64CocycleChart i).basis (order64CocycleChart i).steps
      (order64PackedEquation i) = true := by
  fin_cases i <;> decide +kernel

end Erdos1160
