module

public import Erdos1160.BinaryPackedRows
import all Erdos1160.BinaryPivotCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Evaluating the marked action and square rows of a parent cycle
-/

@[expose] public section

open Finset BigOperators

namespace Erdos1160.CentralChild

open BinaryPivot

/-- The right coefficient row left by the i-th variable in a list of binary products. -/
def productRow (terms : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  xorWords (terms.map fun (a,b) => if a.testBit i then b else 0)

private theorem row_value_sum {m : ℕ} (y : Fin m → ZMod 2) (mask : ℕ) :
    rowValue y mask = ∑ j, bit mask j * y j := by
  apply sum_congr rfl
  intro j _
  by_cases h : mask.testBit j.val <;> simp [bit, h]

/-- A packed list of products evaluates as a linear form in the first group of variables. -/
theorem eval_products {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) (terms : List (ℕ × ℕ)) :
    (terms.map fun (a,b) => rowValue x a * rowValue y b).sum =
      ∑ i, x i * rowValue y (productRow terms i.val) := by
  induction terms with
  | nil => simp [productRow, xorWords, rowValue_zero]
  | cons t ts ih =>
    rcases t with ⟨a,b⟩
    simp only [List.map_cons, List.sum_cons]
    rw [ih, row_value_sum x, sum_mul]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change bit a i * x i * rowValue y b + x i * rowValue y (productRow ts i.val) =
      x i * rowValue y ((if a.testBit i.val then b else 0) ^^^ productRow ts i.val)
    rw [rowValue_xor, mul_add]
    by_cases h : a.testBit i.val <;> simp [bit, h, rowValue_zero]

private theorem square_bit (a : ZMod 2) : a * a = a := by revert a; decide +kernel

/-- A symmetric binary matrix evaluates on the diagonal alone in characteristic two. -/
private theorem symmetric_quadratic (n : ℕ) (x : Fin n → ZMod 2) (m : Fin n → Fin n → ZMod 2)
    (hs : ∀ i j, m i j = m j i) :
    ∑ i, x i * (∑ j, m i j * x j) = ∑ i, m i i * x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t (i : Fin n) := x i.succ
    let u (i j : Fin n) := m i.succ j.succ
    have htail := ih t u (fun i j => hs i.succ j.succ)
    simp only [Fin.sum_univ_succ, mul_add, sum_add_distrib]
    change x 0 * (m 0 0 * x 0) + (∑ i : Fin n, t i * (m i.succ 0 * x 0)) +
      (x 0 * (∑ j : Fin n, m 0 j.succ * t j) + ∑ i, t i * (∑ j, u i j * t j)) =
      m 0 0 * x 0 + ∑ i : Fin n, u i i * t i
    rw [htail, mul_sum]
    have hdiag : x 0 * (m 0 0 * x 0) = m 0 0 * x 0 := by
      rw [mul_left_comm, square_bit]
    have hcross : (∑ j : Fin n, x 0 * (m 0 j.succ * t j)) = ∑ j : Fin n, t j * (m j.succ 0 * x 0) := by
      apply sum_congr rfl
      intro j _
      rw [hs 0 j.succ]
      ring
    rw [hdiag, hcross]
    rw [add_assoc, ← add_assoc (_ : ZMod 2) _ (∑ i : Fin n, u i i * t i), CharTwo.add_self_eq_zero, zero_add]

/-- Checking symmetry and the diagonal of the square matrix suffices to evaluate its contribution. -/
theorem eval_square_products {n : ℕ} (x : Fin n → ZMod 2) (terms : List (ℕ × ℕ)) (diagonal : ℕ)
    (hs : ∀ i j : Fin n, (productRow terms i.val).testBit j.val = (productRow terms j.val).testBit i.val)
    (hd : ∀ i : Fin n, (productRow terms i.val).testBit i.val = diagonal.testBit i.val) :
    (terms.map fun (a,b) => rowValue x a * rowValue x b).sum = rowValue x diagonal := by
  rw [eval_products, row_value_sum x diagonal]
  simp_rw [row_value_sum x (productRow terms _)]
  have h := symmetric_quadratic n x (fun i j => bit (productRow terms i.val) j)
    (fun i j => by simp only [bit, hs i j])
  rw [h]
  apply sum_congr rfl
  intro i _
  simp only [bit, hd]

end Erdos1160.CentralChild
