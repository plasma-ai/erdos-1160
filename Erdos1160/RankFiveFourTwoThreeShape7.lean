module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Finite mixed-kernel shape sums for pivot masks 56 through 63
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

set_option maxRecDepth 20000

private theorem shape_false_56 : tableCost' false 56 = (shapeTotals false)[56]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 56 0) : suffix false 56 a = totals[a.val]! := by
    have he : listedRows 56 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 56 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_57 : tableCost' false 57 = (shapeTotals false)[57]! := by
  let totals : Array ℕ := #[0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 57 0) : suffix false 57 a = totals[a.val]! := by
    have he : listedRows 57 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 57 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_58 : tableCost' false 58 = (shapeTotals false)[58]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 58 0) : suffix false 58 a = totals[a.val]! := by
    have he : listedRows 58 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 58 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_59 : tableCost' false 59 = (shapeTotals false)[59]! := by decide +kernel
private theorem shape_false_60 : tableCost' false 60 = (shapeTotals false)[60]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 60 0) : suffix false 60 a = totals[a.val]! := by
    have he : listedRows 60 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 60 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_61 : tableCost' false 61 = (shapeTotals false)[61]! := by decide +kernel
private theorem shape_false_62 : tableCost' false 62 = (shapeTotals false)[62]! := by
  let totals : Array ℕ := #[0, 0, 0, 0]
  have h (a : Fin 64) (ha : a ∈ listedRows 62 0) : suffix false 62 a = totals[a.val]! := by
    have he : listedRows 62 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 62 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_false_63 : tableCost' false 63 = (shapeTotals false)[63]! := by decide +kernel
private theorem shape_true_56 : tableCost' true 56 = (shapeTotals true)[56]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 128539781234688, 128539781234688, 128539781234688, 128539781234688, 15942918602752, 15942918602752, 15942918602752, 15942918602752]
  have h (a : Fin 64) (ha : a ∈ listedRows 56 0) : suffix true 56 a = totals[a.val]! := by
    have he : listedRows 56 0 = {8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 56 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_57 : tableCost' true 57 = (shapeTotals true)[57]! := by
  let totals : Array ℕ := #[0, 319433897672704]
  have h (a : Fin 64) (ha : a ∈ listedRows 57 0) : suffix true 57 a = totals[a.val]! := by
    have he : listedRows 57 0 = {1} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 57 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_58 : tableCost' true 58 = (shapeTotals true)[58]! := by
  let totals : Array ℕ := #[0, 0, 47588237639680, 47588237639680]
  have h (a : Fin 64) (ha : a ∈ listedRows 58 0) : suffix true 58 a = totals[a.val]! := by
    have he : listedRows 58 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 58 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_59 : tableCost' true 59 = (shapeTotals true)[59]! := by decide +kernel
private theorem shape_true_60 : tableCost' true 60 = (shapeTotals true)[60]! := by
  let totals : Array ℕ := #[0, 0, 0, 0, 47588237639680, 47588237639680, 26285199851520, 26285199851520]
  have h (a : Fin 64) (ha : a ∈ listedRows 60 0) : suffix true 60 a = totals[a.val]! := by
    have he : listedRows 60 0 = {4, 5, 6, 7} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 60 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_61 : tableCost' true 61 = (shapeTotals true)[61]! := by decide +kernel
private theorem shape_true_62 : tableCost' true 62 = (shapeTotals true)[62]! := by
  let totals : Array ℕ := #[0, 0, 70368744177664, 70368744177664]
  have h (a : Fin 64) (ha : a ∈ listedRows 62 0) : suffix true 62 a = totals[a.val]! := by
    have he : listedRows 62 0 = {2, 3} := by decide +kernel
    rw [he] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  calc
    _ = ∑ a ∈ listedRows 62 0, totals[a.val]! := Finset.sum_congr rfl h
    _ = _ := by decide +kernel
private theorem shape_true_63 : tableCost' true 63 = (shapeTotals true)[63]! := by decide +kernel

end Erdos1160.FourTwoThree
