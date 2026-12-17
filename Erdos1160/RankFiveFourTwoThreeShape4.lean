module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 32 through 39
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_32 : tableCost' false 32 = (shapeTotals false)[32]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 32 0) : suffix false 32 a = totals[a.val]! := by
    have he : listedRows 32 0 = {32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 32 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_33 : tableCost' false 33 = (shapeTotals false)[33]! := by decide +kernel
private theorem shape_false_34 : tableCost' false 34 = (shapeTotals false)[34]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 34 0) : suffix false 34 a = totals[a.val]! := by
    have he : listedRows 34 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 34 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_35 : tableCost' false 35 = (shapeTotals false)[35]! := by decide +kernel
private theorem shape_false_36 : tableCost' false 36 = (shapeTotals false)[36]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 36 0) : suffix false 36 a = totals[a.val]! := by
    have he : listedRows 36 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 36 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_37 : tableCost' false 37 = (shapeTotals false)[37]! := by decide +kernel
private theorem shape_false_38 : tableCost' false 38 = (shapeTotals false)[38]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 38 0) : suffix false 38 a = totals[a.val]! := by
    have he : listedRows 38 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 38 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_39 : tableCost' false 39 = (shapeTotals false)[39]! := by decide +kernel
private theorem shape_true_32 : tableCost' true 32 = (shapeTotals true)[32]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 32 0) : suffix true 32 a = totals[a.val]! := by
    have he : listedRows 32 0 = {32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 32 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_33 : tableCost' true 33 = (shapeTotals true)[33]! := by decide +kernel
private theorem shape_true_34 : tableCost' true 34 = (shapeTotals true)[34]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 34 0) : suffix true 34 a = totals[a.val]! := by
    have he : listedRows 34 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 34 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_35 : tableCost' true 35 = (shapeTotals true)[35]! := by decide +kernel
private theorem shape_true_36 : tableCost' true 36 = (shapeTotals true)[36]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 36 0) : suffix true 36 a = totals[a.val]! := by
    have he : listedRows 36 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 36 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_37 : tableCost' true 37 = (shapeTotals true)[37]! := by decide +kernel
private theorem shape_true_38 : tableCost' true 38 = (shapeTotals true)[38]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 38 0) : suffix true 38 a = totals[a.val]! := by
    have he : listedRows 38 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 38 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_39 : tableCost' true 39 = (shapeTotals true)[39]! := by decide +kernel

end Erdos1160.FourTwoThree
