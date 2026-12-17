module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 16 through 23
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_16 : tableCost' false 16 = (shapeTotals false)[16]! := by decide +kernel
private theorem shape_false_17 : tableCost' false 17 = (shapeTotals false)[17]! := by decide +kernel
private theorem shape_false_18 : tableCost' false 18 = (shapeTotals false)[18]! := by decide +kernel
private theorem shape_false_19 : tableCost' false 19 = (shapeTotals false)[19]! := by decide +kernel
private theorem shape_false_20 : tableCost' false 20 = (shapeTotals false)[20]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 20 0) : suffix false 20 a = totals[a.val]! := by
    have he : listedRows 20 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 20 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_21 : tableCost' false 21 = (shapeTotals false)[21]! := by decide +kernel
private theorem shape_false_22 : tableCost' false 22 = (shapeTotals false)[22]! := by decide +kernel
private theorem shape_false_23 : tableCost' false 23 = (shapeTotals false)[23]! := by decide +kernel
private theorem shape_true_16 : tableCost' true 16 = (shapeTotals true)[16]! := by decide +kernel
private theorem shape_true_17 : tableCost' true 17 = (shapeTotals true)[17]! := by decide +kernel
private theorem shape_true_18 : tableCost' true 18 = (shapeTotals true)[18]! := by decide +kernel
private theorem shape_true_19 : tableCost' true 19 = (shapeTotals true)[19]! := by decide +kernel
private theorem shape_true_20 : tableCost' true 20 = (shapeTotals true)[20]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 20 0) : suffix true 20 a = totals[a.val]! := by
    have he : listedRows 20 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 20 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_21 : tableCost' true 21 = (shapeTotals true)[21]! := by decide +kernel
private theorem shape_true_22 : tableCost' true 22 = (shapeTotals true)[22]! := by decide +kernel
private theorem shape_true_23 : tableCost' true 23 = (shapeTotals true)[23]! := by decide +kernel

end Erdos1160.FourTwoThree
