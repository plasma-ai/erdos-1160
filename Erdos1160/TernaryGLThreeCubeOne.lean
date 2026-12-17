module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Elements of cube one in the ternary general linear group

The first row partitions the matrices into twenty-seven finite
counts. Within each part, multiplying the entries directly checks
the remaining two rows.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixGroups

namespace Erdos1160

private abbrev T := ZMod 3
private abbrev M := Matrix (Fin 3) (Fin 3) T
private abbrev Row := T × T × T
private abbrev Entries := Row × Row × Row

private def entriesMatrix (x : Entries) : M :=
  !![x.1.1, x.1.2.1, x.1.2.2;
    x.2.1.1, x.2.1.2.1, x.2.1.2.2;
    x.2.2.1, x.2.2.2.1, x.2.2.2.2]

private def matrixEntries (A : M) : Entries :=
  ((A 0 0, A 0 1, A 0 2), (A 1 0, A 1 1, A 1 2), (A 2 0, A 2 1, A 2 2))

private theorem matrixEntries_entriesMatrix (x : Entries) : matrixEntries (entriesMatrix x) = x := rfl

private theorem entriesMatrix_matrixEntries (A : M) : entriesMatrix (matrixEntries A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def entriesOne : Entries := ((1, 0, 0), (0, 1, 0), (0, 0, 1))

private theorem entriesMatrix_one : entriesMatrix entriesOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def rowProduct (r : Row) (y : Entries) : Row :=
  (r.1 * y.1.1 + r.2.1 * y.2.1.1 + r.2.2 * y.2.2.1,
    r.1 * y.1.2.1 + r.2.1 * y.2.1.2.1 + r.2.2 * y.2.2.2.1,
    r.1 * y.1.2.2 + r.2.1 * y.2.1.2.2 + r.2.2 * y.2.2.2.2)

private def entriesProduct (x y : Entries) : Entries :=
  (rowProduct x.1 y, rowProduct x.2.1 y, rowProduct x.2.2 y)

private theorem entriesMatrix_product (x y : Entries) :
    entriesMatrix (entriesProduct x y) = entriesMatrix x * entriesMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entriesMatrix, entriesProduct, rowProduct, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

private def cubeOneEntries (x : Entries) : Prop :=
  entriesProduct (entriesProduct x x) x = entriesOne

private instance (x : Entries) : Decidable (cubeOneEntries x) := by
  unfold cubeOneEntries
  infer_instance

private abbrev CubeOneRows (r : Row) := {p : Row × Row // cubeOneEntries (r, p)}

private def cubeOneRowsEquiv : {x : Entries // cubeOneEntries x} ≃ Σ r : Row, CubeOneRows r where
  toFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv := by rintro ⟨⟨r, p⟩, h⟩; rfl
  right_inv := by rintro ⟨r, ⟨p, h⟩⟩; rfl

private def rowCap (r : Row) : ℕ :=
  if r.2 = (0, 0) then if r.1 = 1 then 81 else 0 else 27

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem card_cubeOneRows_le (r : Row) : Nat.card (CubeOneRows r) ≤ rowCap r := by
  rcases r with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    rw [Nat.card_eq_fintype_card]
    decide +kernel

private theorem card_cubeOneEntries_le : Nat.card {x : Entries // cubeOneEntries x} ≤ 729 := by
  rw [Nat.card_congr cubeOneRowsEquiv, Nat.card_sigma]
  calc
    _ ≤ ∑ r : Row, rowCap r := Finset.sum_le_sum fun r _ => card_cubeOneRows_le r
    _ = 729 := by decide +kernel

/-- At most 729 elements of the ternary general linear group in dimension
three have cube equal to the identity. -/
theorem card_cube_one_ternary_gl_three_le :
    Nat.card {x : GL (Fin 3) (ZMod 3) // x ^ 3 = 1} ≤ 729 := by
  let f (x : {x : GL (Fin 3) T // x ^ 3 = 1}) : {a : Entries // cubeOneEntries a} :=
    ⟨matrixEntries x.val.val, by
      apply Function.LeftInverse.injective matrixEntries_entriesMatrix
      rw [entriesMatrix_product, entriesMatrix_product, entriesMatrix_matrixEntries, entriesMatrix_one]
      have h := congrArg (fun X : GL (Fin 3) T => X.val) x.property
      simpa only [show (3 : ℕ) = 2 + 1 by rfl, pow_succ _ 2, pow_two,
        Units.val_mul, Units.val_one] using h⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    have he := congrArg (fun z : {a : Entries // cubeOneEntries a} => entriesMatrix z.val) h
    simpa only [f, entriesMatrix_matrixEntries] using he
  exact (Nat.card_le_card_of_injective f hf).trans card_cubeOneEntries_le

end Erdos1160

/-- info: 'Erdos1160.card_cube_one_ternary_gl_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cube_one_ternary_gl_three_le
