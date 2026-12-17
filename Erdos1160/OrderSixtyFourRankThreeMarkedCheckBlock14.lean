module

public import Erdos1160.OrderSixtyFourRankThreeMarkedData
import Mathlib.Tactic.FinCases

/-!
# Marked order-64 root checks for block 14
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- The generator words and marked maps in this block pass the checker. -/
theorem order64RankThreeMarkedcheckedBlock14 (i : Fin 8) :
    let j : Fin 137 := ⟨112 + i.val, by omega⟩
    (order64RankThreeMarkedRow j).Checked (order64RankThreeMarkedChart j) := by
  fin_cases i <;> decide +kernel

end Erdos1160
