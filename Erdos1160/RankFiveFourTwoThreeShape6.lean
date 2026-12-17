module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 48 through 55
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_48 : tableCost' false 48 = (shapeTotals false)[48]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 48 0) : suffix false 48 a = totals[a.val]! := by
    have he : listedRows 48 0 = {16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 48 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_49 : tableCost' false 49 = (shapeTotals false)[49]! := by
  let totals : Array ℕ := #[0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 49 0) : suffix false 49 a = totals[a.val]! := by
    have he : listedRows 49 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 49 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_50 : tableCost' false 50 = (shapeTotals false)[50]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 50 0) : suffix false 50 a = totals[a.val]! := by
    have he : listedRows 50 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 50 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_51 : tableCost' false 51 = (shapeTotals false)[51]! := by decide +kernel
private theorem shape_false_52 : tableCost' false 52 = (shapeTotals false)[52]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 52 0) : suffix false 52 a = totals[a.val]! := by
    have he : listedRows 52 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 52 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_53 : tableCost' false 53 = (shapeTotals false)[53]! := by
  let totals : Array ℕ := #[0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 53 0) : suffix false 53 a = totals[a.val]! := by
    have he : listedRows 53 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 53 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_54 : tableCost' false 54 = (shapeTotals false)[54]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 54 0) : suffix false 54 a = totals[a.val]! := by
    have he : listedRows 54 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 54 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_55 : tableCost' false 55 = (shapeTotals false)[55]! := by decide +kernel
private theorem shape_true_48 : tableCost' true 48 = (shapeTotals true)[48]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 238319145320448, 158879430213632, 238319145320448, 158879430213632, 198599287767040, 198599287767040, 198599287767040, 198599287767040, 238319145320448, 158879430213632, 158879430213632, 238319145320448, 198599287767040, 198599287767040, 198599287767040, 198599287767040]
  have h (a : Fin 64) (ha : a ∈ listedRows 48 0) : suffix true 48 a = totals[a.val]! := by
    have he : listedRows 48 0 = {16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 48 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_49 : tableCost' true 49 = (shapeTotals true)[49]! := by
  let totals : Array ℕ := #[0, 101945343737856]
  have h (a : Fin 64) (ha : a ∈ listedRows 49 0) : suffix true 49 a = totals[a.val]! := by
    have he : listedRows 49 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 49 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_50 : tableCost' true 50 = (shapeTotals true)[50]! := by
  let totals : Array ℕ := #[0, 0, 319408127868928, 319408127868928]
  have h (a : Fin 64) (ha : a ∈ listedRows 50 0) : suffix true 50 a = totals[a.val]! := by
    have he : listedRows 50 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 50 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_51 : tableCost' true 51 = (shapeTotals true)[51]! := by decide +kernel
private theorem shape_true_52 : tableCost' true 52 = (shapeTotals true)[52]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 25975962206208, 25975962206208, 25975962206208, 25975962206208]
  have h (a : Fin 64) (ha : a ∈ listedRows 52 0) : suffix true 52 a = totals[a.val]! := by
    have he : listedRows 52 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 52 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_53 : tableCost' true 53 = (shapeTotals true)[53]! := by
  let totals : Array ℕ := #[0, 50577534877696]
  have h (a : Fin 64) (ha : a ∈ listedRows 53 0) : suffix true 53 a = totals[a.val]! := by
    have he : listedRows 53 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 53 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_54 : tableCost' true 54 = (shapeTotals true)[54]! := by
  let totals : Array ℕ := #[0, 0, 281474976710656, 281474976710656]
  have h (a : Fin 64) (ha : a ∈ listedRows 54 0) : suffix true 54 a = totals[a.val]! := by
    have he : listedRows 54 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 54 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_55 : tableCost' true 55 = (shapeTotals true)[55]! := by decide +kernel

end Erdos1160.FourTwoThree
