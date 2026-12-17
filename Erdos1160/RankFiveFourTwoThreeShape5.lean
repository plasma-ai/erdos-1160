module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 40 through 47
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_40 : tableCost' false 40 = (shapeTotals false)[40]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 40 0) : suffix false 40 a = totals[a.val]! := by
    have he : listedRows 40 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 40 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_41 : tableCost' false 41 = (shapeTotals false)[41]! := by
  let totals : Array ℕ := #[0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 41 0) : suffix false 41 a = totals[a.val]! := by
    have he : listedRows 41 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 41 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_42 : tableCost' false 42 = (shapeTotals false)[42]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 42 0) : suffix false 42 a = totals[a.val]! := by
    have he : listedRows 42 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 42 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_43 : tableCost' false 43 = (shapeTotals false)[43]! := by decide +kernel
private theorem shape_false_44 : tableCost' false 44 = (shapeTotals false)[44]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 44 0) : suffix false 44 a = totals[a.val]! := by
    have he : listedRows 44 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 44 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_45 : tableCost' false 45 = (shapeTotals false)[45]! := by decide +kernel
private theorem shape_false_46 : tableCost' false 46 = (shapeTotals false)[46]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 46 0) : suffix false 46 a = totals[a.val]! := by
    have he : listedRows 46 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 46 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_47 : tableCost' false 47 = (shapeTotals false)[47]! := by decide +kernel
private theorem shape_true_40 : tableCost' true 40 = (shapeTotals true)[40]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 564049465049088, 564049465049088, 35184372088832, 35184372088832, 299616918568960, 299616918568960, 299616918568960, 299616918568960]
  have h (a : Fin 64) (ha : a ∈ listedRows 40 0) : suffix true 40 a = totals[a.val]! := by
    have he : listedRows 40 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 40 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_41 : tableCost' true 41 = (shapeTotals true)[41]! := by
  let totals : Array ℕ := #[0, 9316711777959936]
  have h (a : Fin 64) (ha : a ∈ listedRows 41 0) : suffix true 41 a = totals[a.val]! := by
    have he : listedRows 41 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 41 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_42 : tableCost' true 42 = (shapeTotals true)[42]! := by
  let totals : Array ℕ := #[0, 0, 444477575528448, 444477575528448]
  have h (a : Fin 64) (ha : a ∈ listedRows 42 0) : suffix true 42 a = totals[a.val]! := by
    have he : listedRows 42 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 42 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_43 : tableCost' true 43 = (shapeTotals true)[43]! := by decide +kernel
private theorem shape_true_44 : tableCost' true 44 = (shapeTotals true)[44]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 446951476690944, 446951476690944, 446951476690944, 446951476690944]
  have h (a : Fin 64) (ha : a ∈ listedRows 44 0) : suffix true 44 a = totals[a.val]! := by
    have he : listedRows 44 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 44 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_45 : tableCost' true 45 = (shapeTotals true)[45]! := by decide +kernel
private theorem shape_true_46 : tableCost' true 46 = (shapeTotals true)[46]! := by
  let totals : Array ℕ := #[0, 0, 1125899906842624, 1125899906842624]
  have h (a : Fin 64) (ha : a ∈ listedRows 46 0) : suffix true 46 a = totals[a.val]! := by
    have he : listedRows 46 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 46 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_47 : tableCost' true 47 = (shapeTotals true)[47]! := by decide +kernel

end Erdos1160.FourTwoThree
