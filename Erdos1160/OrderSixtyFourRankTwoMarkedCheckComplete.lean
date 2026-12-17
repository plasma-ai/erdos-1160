module

public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock00
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock01
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock02
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock03
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock04
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock05
public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckBlock06
import Mathlib.Tactic.FinCases

/-!
# Combining the rank-two marked root checks
-/

@[expose] public section

namespace Erdos1160

private theorem checkedBlock (b : Fin 7)
    (i : Fin (min 8 (53 - b.val * 8))) :
    let j : Fin 53 := ⟨b.val * 8 + i.val, by omega⟩
    (order64RankTwoMarkedRow j).Checked (order64RankTwoMarkedChart j) := by
  fin_cases b
  · exact order64RankTwoMarkedcheckedBlock00 i
  · exact order64RankTwoMarkedcheckedBlock01 i
  · exact order64RankTwoMarkedcheckedBlock02 i
  · exact order64RankTwoMarkedcheckedBlock03 i
  · exact order64RankTwoMarkedcheckedBlock04 i
  · exact order64RankTwoMarkedcheckedBlock05 i
  · exact order64RankTwoMarkedcheckedBlock06 i

/-- Every stored rank-two marked root passes the checker. -/
theorem order64RankTwoMarkedchecked (j : Fin 53) :
    (order64RankTwoMarkedRow j).Checked (order64RankTwoMarkedChart j) := by
  let b : Fin 7 := ⟨j.val / 8, by omega⟩
  let i : Fin (min 8 (53 - b.val * 8)) :=
    ⟨j.val % 8, by dsimp [b]; omega⟩
  have hj : (⟨b.val * 8 + i.val, by omega⟩ : Fin 53) = j := by
    apply Fin.ext
    dsimp [b, i]
    omega
  simpa only [hj] using checkedBlock b i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The number of retained rank-two marked pairs. -/
theorem order64RankTwoMarkedretained_card :
    Nat.card (OrderSixtyFourMarkedRoot.Retained order64RankTwoMarkedRow) = 177 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end Erdos1160
