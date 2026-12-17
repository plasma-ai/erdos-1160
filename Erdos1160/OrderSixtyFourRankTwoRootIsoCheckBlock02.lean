module

public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckCommon

import Mathlib.Tactic.FinCases

/-!
# Root isomorphism checks for witness block 2
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- The label witnesses in this block pass the group isomorphism checker. -/
theorem order64RankTwoRootIsocheckedBlock02 (i : Fin 25) :
    order64RankTwoRootIsoChecked order64RankTwoRootIsoNonidentityIndices[50 + i.val]! := by
  fin_cases i <;> decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order64RankTwoRootIsocheckedBlock02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64RankTwoRootIsocheckedBlock02
