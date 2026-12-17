module

public import Erdos1160.RankFourGrowthData

import Mathlib.Tactic.FinCases

/-!
# Numerical growth weights, representative block 6
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
/-- Exhaustive arithmetic for each selected entry in this block. -/
theorem rankFourGrowthWeightCheckedBlock06 (i : Fin 8) :
    (rankFourGrowthData (Fin.ofNat 68 (60 + i.val))).totalWeight =
      rankFourGrowthWeightData (Fin.ofNat 68 (60 + i.val)) := by
  fin_cases i <;> decide +kernel

end Erdos1160

#print axioms Erdos1160.rankFourGrowthWeightCheckedBlock06
