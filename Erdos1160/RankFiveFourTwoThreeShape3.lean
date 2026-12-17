module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 24 through 31
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_24 : tableCost' false 24 = (shapeTotals false)[24]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 24 0) : suffix false 24 a = totals[a.val]! := by
    have he : listedRows 24 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 24 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_25 : tableCost' false 25 = (shapeTotals false)[25]! := by decide +kernel
private theorem shape_false_26 : tableCost' false 26 = (shapeTotals false)[26]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 26 0) : suffix false 26 a = totals[a.val]! := by
    have he : listedRows 26 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 26 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_27 : tableCost' false 27 = (shapeTotals false)[27]! := by decide +kernel
private theorem shape_false_28 : tableCost' false 28 = (shapeTotals false)[28]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 28 0) : suffix false 28 a = totals[a.val]! := by
    have he : listedRows 28 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 28 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_29 : tableCost' false 29 = (shapeTotals false)[29]! := by decide +kernel
private theorem shape_false_30 : tableCost' false 30 = (shapeTotals false)[30]! := by decide +kernel
private theorem shape_false_31 : tableCost' false 31 = (shapeTotals false)[31]! := by decide +kernel
private theorem shape_true_24 : tableCost' true 24 = (shapeTotals true)[24]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 282024732524544, 282024732524544, 282024732524544, 282024732524544, 17592186044416, 17592186044416, 17592186044416, 17592186044416]
  have h (a : Fin 64) (ha : a ∈ listedRows 24 0) : suffix true 24 a = totals[a.val]! := by
    have he : listedRows 24 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 24 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_25 : tableCost' true 25 = (shapeTotals true)[25]! := by decide +kernel
private theorem shape_true_26 : tableCost' true 26 = (shapeTotals true)[26]! := by
  let totals : Array ℕ := #[0, 0, 292744970895360, 292744970895360]
  have h (a : Fin 64) (ha : a ∈ listedRows 26 0) : suffix true 26 a = totals[a.val]! := by
    have he : listedRows 26 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 26 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_27 : tableCost' true 27 = (shapeTotals true)[27]! := by decide +kernel
private theorem shape_true_28 : tableCost' true 28 = (shapeTotals true)[28]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 290271069732864, 290271069732864, 290271069732864, 290271069732864]
  have h (a : Fin 64) (ha : a ∈ listedRows 28 0) : suffix true 28 a = totals[a.val]! := by
    have he : listedRows 28 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 28 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_29 : tableCost' true 29 = (shapeTotals true)[29]! := by decide +kernel
private theorem shape_true_30 : tableCost' true 30 = (shapeTotals true)[30]! := by decide +kernel
private theorem shape_true_31 : tableCost' true 31 = (shapeTotals true)[31]! := by decide +kernel

end Erdos1160.FourTwoThree
