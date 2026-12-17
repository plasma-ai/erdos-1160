module

public import Erdos1160.CentralTwoLabeledColumns

/-!
# Generator-column equations with a single product prefix

Associativity allows each word walk to carry the current product.
A right-generator lookup then advances it without evaluating the
earlier word again.
-/

@[expose] public section

namespace Erdos1160.CentralTwoLabeledColumns

open BinaryPivot

variable {n d s : ℕ} (w : CentralTwoLabeledColumns n d s)

/-- Walk the word from the supplied product using only right-generator products. -/
def walkRight (step : Fin n → Fin d → Fin n) : Fin n → List (Fin d) → ℕ
  | _, [] => 0
  | a, i :: tail =>
    ((w.columnIndex a i).map unit).getD 0 ^^^ walkRight step (step a i) tail

/-- Form a pivot equation with the shorter generator walk. -/
def equationRight (mul : Fin n → Fin n → Fin n) (step : Fin n → Fin d → Fin n)
    (triple : ℕ → Fin n × Fin n × Fin d) (r : ℕ) : ℕ :=
  let (a, b, i) := triple r
  w.walkRight step a (w.word b) ^^^
    ((w.columnIndex (mul a b) i).map unit).getD 0 ^^^
    ((w.columnIndex b i).map unit).getD 0 ^^^
    w.walkRight step a (w.word (step b i))

private theorem walkRight_eq (mul : Fin n → Fin n → Fin n) (step : Fin n → Fin d → Fin n)
    (hstep : ∀ a i, step a i = mul a (w.generator i))
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (a b : Fin n) (word : List (Fin d)) :
    w.walkRight step (mul a b) word = w.walk mul a b word := by
  induction word generalizing b with
  | nil => rfl
  | cons i tail ih =>
    simp only [walkRight, walk, hstep, hassoc, ih]

/-- Associativity and the checked generator products justify the shorter equation. -/
theorem equationRight_eq (mul : Fin n → Fin n → Fin n) (one : Fin n)
    (step : Fin n → Fin d → Fin n) (hstep : ∀ a i, step a i = mul a (w.generator i))
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hone : ∀ a, mul a one = a)
    (triple : ℕ → Fin n × Fin n × Fin d) :
    w.equationRight mul step triple = w.equation mul one triple := by
  have hwalk (a : Fin n) (word : List (Fin d)) :
      w.walkRight step a word = w.walk mul a one word := by
    simpa only [hone] using w.walkRight_eq mul step hstep hassoc a one word
  funext r
  simp only [equationRight, equation, hwalk, hstep]

end Erdos1160.CentralTwoLabeledColumns

/-- info: 'Erdos1160.CentralTwoLabeledColumns.equationRight_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoLabeledColumns.equationRight_eq
