module

public import Erdos1160.OrderSixtyFourRankTwoMarkedData
import Mathlib.Tactic.FinCases

/-!
# Marked order-64 root checks for block 4
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- The generator words and marked maps in this block pass the checker. -/
theorem order64RankTwoMarkedcheckedBlock04 (i : Fin 8) :
    let j : Fin 53 := ⟨32 + i.val, by omega⟩
    (order64RankTwoMarkedRow j).Checked (order64RankTwoMarkedChart j) := by
  fin_cases i <;> decide +kernel

end Erdos1160
