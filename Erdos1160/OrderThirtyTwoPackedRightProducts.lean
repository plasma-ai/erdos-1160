module

public import Erdos1160.OrderThirtyTwoPackedRightProductsData

import Mathlib.Tactic.FinCases

/-!
# Checking the order-32 right-generator tables
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- Each stored generator-product table agrees with its quotient model. -/
theorem order32PackedRightProductsCode_valid (i : Fin 90) :
    PackedParentProductsMatch i (order32PackedRightProductsCode i) := by
  fin_cases i <;> decide +kernel

end Erdos1160
