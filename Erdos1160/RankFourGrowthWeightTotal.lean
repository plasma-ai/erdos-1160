module

public import Erdos1160.RankFourGrowthWeightBlock00
public import Erdos1160.RankFourGrowthWeightBlock01
public import Erdos1160.RankFourGrowthWeightBlock02
public import Erdos1160.RankFourGrowthWeightBlock03
public import Erdos1160.RankFourGrowthWeightBlock04
public import Erdos1160.RankFourGrowthWeightBlock05
public import Erdos1160.RankFourGrowthWeightBlock06

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The sum of the marked rank-four growth weights
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem checkedBlock (b : Fin 7) (i : Fin (min 10 (68 - b.val * 10))) :
    (rankFourGrowthData (Fin.ofNat 68 (b.val * 10 + i.val))).totalWeight =
      rankFourGrowthWeightData (Fin.ofNat 68 (b.val * 10 + i.val)) := by
  fin_cases b
  · exact rankFourGrowthWeightCheckedBlock00 i
  · exact rankFourGrowthWeightCheckedBlock01 i
  · exact rankFourGrowthWeightCheckedBlock02 i
  · exact rankFourGrowthWeightCheckedBlock03 i
  · exact rankFourGrowthWeightCheckedBlock04 i
  · exact rankFourGrowthWeightCheckedBlock05 i
  · exact rankFourGrowthWeightCheckedBlock06 i

/-- The evaluator gives the recorded weight for every representative. -/
theorem rank_four_growth_weight_exact (j : Fin 68) :
    (rankFourGrowthData j).totalWeight = rankFourGrowthWeightData j := by
  let b : Fin 7 := ⟨j.val / 10, by omega⟩
  let i : Fin (min 10 (68 - b.val * 10)) := ⟨j.val % 10, by dsimp [b]; omega⟩
  have hindex : b.val * 10 + i.val = j.val := by dsimp [b, i]; omega
  have hfin : Fin.ofNat 68 (b.val * 10 + i.val) = j := by
    apply Fin.ext
    change (b.val * 10 + i.val) % 68 = j.val
    rw [hindex, Nat.mod_eq_of_lt j.isLt]
  simpa only [hfin] using checkedBlock b i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
/-- The sum of the two-step growth weights over the 68 representative roots. -/
theorem rank_four_growth_total_weight :
    (∑ j : Fin 68, (rankFourGrowthData j).totalWeight) = 8429074644992 := by
  calc
    _ = ∑ j : Fin 68, rankFourGrowthWeightData j :=
      sum_congr rfl fun j _ => rank_four_growth_weight_exact j
    _ = _ := by decide +kernel

end Erdos1160

#print axioms Erdos1160.rank_four_growth_total_weight
