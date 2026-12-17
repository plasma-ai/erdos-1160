module

public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock00
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock01
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock02
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock03
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock04
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock05
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock06
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock07
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock08
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock09
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock10
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock11
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock12
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock13
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock14
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock15
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock16
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckBlock17
import Mathlib.Tactic.FinCases

/-!
# Combining the rank-three marked root checks
-/

@[expose] public section

namespace Erdos1160

private theorem checkedBlock (b : Fin 18)
    (i : Fin (min 8 (137 - b.val * 8))) :
    let j : Fin 137 := ⟨b.val * 8 + i.val, by omega⟩
    (order64RankThreeMarkedRow j).Checked (order64RankThreeMarkedChart j) := by
  fin_cases b
  · exact order64RankThreeMarkedcheckedBlock00 i
  · exact order64RankThreeMarkedcheckedBlock01 i
  · exact order64RankThreeMarkedcheckedBlock02 i
  · exact order64RankThreeMarkedcheckedBlock03 i
  · exact order64RankThreeMarkedcheckedBlock04 i
  · exact order64RankThreeMarkedcheckedBlock05 i
  · exact order64RankThreeMarkedcheckedBlock06 i
  · exact order64RankThreeMarkedcheckedBlock07 i
  · exact order64RankThreeMarkedcheckedBlock08 i
  · exact order64RankThreeMarkedcheckedBlock09 i
  · exact order64RankThreeMarkedcheckedBlock10 i
  · exact order64RankThreeMarkedcheckedBlock11 i
  · exact order64RankThreeMarkedcheckedBlock12 i
  · exact order64RankThreeMarkedcheckedBlock13 i
  · exact order64RankThreeMarkedcheckedBlock14 i
  · exact order64RankThreeMarkedcheckedBlock15 i
  · exact order64RankThreeMarkedcheckedBlock16 i
  · exact order64RankThreeMarkedcheckedBlock17 i

/-- Every stored rank-three marked root passes the checker. -/
theorem order64RankThreeMarkedchecked (j : Fin 137) :
    (order64RankThreeMarkedRow j).Checked (order64RankThreeMarkedChart j) := by
  let b : Fin 18 := ⟨j.val / 8, by omega⟩
  let i : Fin (min 8 (137 - b.val * 8)) :=
    ⟨j.val % 8, by dsimp [b]; omega⟩
  have hj : (⟨b.val * 8 + i.val, by omega⟩ : Fin 137) = j := by
    apply Fin.ext
    dsimp [b, i]
    omega
  simpa only [hj] using checkedBlock b i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The number of retained rank-three marked pairs. -/
theorem order64RankThreeMarkedretained_card :
    Nat.card (OrderSixtyFourMarkedRoot.Retained order64RankThreeMarkedRow) = 882 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end Erdos1160
