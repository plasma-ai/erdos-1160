module

public import Erdos1160.BinaryPivotCertificate

/-!
# Packed coefficient rows

Exclusive-or is addition of rows, and evaluating a row at a binary vector
preserves addition. This lets the same cocycle formulas construct packed
rows and evaluate their equations.
-/

@[expose] public section

namespace Erdos1160.BinaryPivot

/-- A row of binary coefficients, stored as bits of a natural number. -/
@[ext] structure PackedRow where
  bits : ℕ

namespace PackedRow

instance : Zero PackedRow := ⟨⟨0⟩⟩

instance : Add PackedRow := ⟨fun a b => ⟨a.bits ^^^ b.bits⟩⟩

instance : AddCommMonoid PackedRow where
  add_assoc a b c := PackedRow.ext (Nat.xor_assoc a.bits b.bits c.bits)
  zero_add a := PackedRow.ext (Nat.zero_xor a.bits)
  add_zero a := PackedRow.ext (Nat.xor_zero a.bits)
  add_comm a b := PackedRow.ext (Nat.xor_comm a.bits b.bits)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Represent a selected coordinate by its unit row, or an omitted coordinate by zero. -/
def ofIndex {n : ℕ} (j : Option (Fin n)) : PackedRow :=
  ⟨j.map unit |>.getD 0⟩

/-- Evaluation of a packed row is additive in the row. -/
def evaluate {n : ℕ} (x : Fin n → ZMod 2) : PackedRow →+ ZMod 2 where
  toFun row := rowValue x row.bits
  map_zero' := rowValue_zero x
  map_add' a b := rowValue_xor x a.bits b.bits

@[simp] theorem evaluate_apply {n : ℕ} (x : Fin n → ZMod 2) (row : PackedRow) :
    evaluate x row = rowValue x row.bits := rfl

@[simp] theorem evaluate_ofIndex {n : ℕ} (x : Fin n → ZMod 2) (j : Option (Fin n)) :
    evaluate x (ofIndex j) = (j.map x).getD 0 := by
  cases j with
  | none => exact rowValue_zero x
  | some j => exact rowValue_unit x j

end PackedRow

end Erdos1160.BinaryPivot

/-- info: 'Erdos1160.BinaryPivot.PackedRow.evaluate_ofIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryPivot.PackedRow.evaluate_ofIndex
