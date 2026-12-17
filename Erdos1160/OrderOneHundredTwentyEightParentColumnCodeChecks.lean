module

public import Erdos1160.OrderOneHundredTwentyEightParentColumnCodes

import Mathlib.Tactic.FinCases

/-!
# Checking the stored order-64 column codes
-/

@[expose] public section

namespace Erdos1160

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Each stored column code is the assignment at its recorded parent and root. -/
theorem order128StoredParentColumn_spec (i : Fin 90)
    (j : Fin (order128StoredParentColumns i).size) :
    (order128StoredParentColumn i j.val).2 =
      order64ColumnCode i (order128StoredParentColumn i j.val).1 := by
  revert j
  fin_cases i <;> decide +kernel

/-- info: 'Erdos1160.order128StoredParentColumn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order128StoredParentColumn_spec

end Erdos1160
