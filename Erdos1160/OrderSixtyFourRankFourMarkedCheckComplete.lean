module

public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock00
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock01
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock02
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock03
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock04
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock05
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock06
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock07
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckBlock08
import Mathlib.Tactic.FinCases

/-!
# Combining the rank-four marked root checks
-/

@[expose] public section

namespace Erdos1160

private theorem checkedBlock (b : Fin 9)
    (i : Fin (min 8 (68 - b.val * 8))) :
    let j : Fin 68 := ⟨b.val * 8 + i.val, by omega⟩
    (order64RankFourMarkedRow j).Checked (order64RankFourMarkedChart j) := by
  fin_cases b
  · exact order64RankFourMarkedcheckedBlock00 i
  · exact order64RankFourMarkedcheckedBlock01 i
  · exact order64RankFourMarkedcheckedBlock02 i
  · exact order64RankFourMarkedcheckedBlock03 i
  · exact order64RankFourMarkedcheckedBlock04 i
  · exact order64RankFourMarkedcheckedBlock05 i
  · exact order64RankFourMarkedcheckedBlock06 i
  · exact order64RankFourMarkedcheckedBlock07 i
  · exact order64RankFourMarkedcheckedBlock08 i

/-- Every stored rank-four marked root passes the checker. -/
theorem order64RankFourMarkedchecked (j : Fin 68) :
    (order64RankFourMarkedRow j).Checked (order64RankFourMarkedChart j) := by
  let b : Fin 9 := ⟨j.val / 8, by omega⟩
  let i : Fin (min 8 (68 - b.val * 8)) :=
    ⟨j.val % 8, by dsimp [b]; omega⟩
  have hj : (⟨b.val * 8 + i.val, by omega⟩ : Fin 68) = j := by
    apply Fin.ext
    dsimp [b, i]
    omega
  simpa only [hj] using checkedBlock b i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The number of retained rank-four marked pairs. -/
theorem order64RankFourMarkedretained_card :
    Nat.card (OrderSixtyFourMarkedRoot.Retained order64RankFourMarkedRow) = 810 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end Erdos1160
