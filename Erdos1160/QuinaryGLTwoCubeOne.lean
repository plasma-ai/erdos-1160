module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Elements of cube one in the quinary general linear group

Multiplying the four matrix entries directly checks which matrices
have cube equal to the identity.
-/

@[expose] public section

open scoped Matrix MatrixGroups

namespace Erdos1160

private abbrev F := ZMod 5
private abbrev M := Matrix (Fin 2) (Fin 2) F
private abbrev Entries := F × F × F × F

private def entriesMatrix (x : Entries) : M :=
  !![x.1, x.2.1; x.2.2.1, x.2.2.2]

private def matrixEntries (A : M) : Entries := (A 0 0, A 0 1, A 1 0, A 1 1)

private theorem matrixEntries_entriesMatrix (x : Entries) : matrixEntries (entriesMatrix x) = x := rfl

private theorem entriesMatrix_matrixEntries (A : M) : entriesMatrix (matrixEntries A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def entriesOne : Entries := (1, 0, 0, 1)

private theorem entriesMatrix_one : entriesMatrix entriesOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def entriesProduct (x y : Entries) : Entries :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private theorem entriesMatrix_product (x y : Entries) :
    entriesMatrix (entriesProduct x y) = entriesMatrix x * entriesMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entriesMatrix, entriesProduct, Matrix.mul_apply, Fin.sum_univ_two]

private def cubeOneEntries (x : Entries) : Prop :=
  entriesProduct (entriesProduct x x) x = entriesOne

private instance (x : Entries) : Decidable (cubeOneEntries x) := by
  unfold cubeOneEntries
  infer_instance

set_option maxRecDepth 10000 in
private theorem card_cube_one_entries : Nat.card {x : Entries // cubeOneEntries x} = 21 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At most 21 elements of the quinary general linear group in dimension
two have cube equal to the identity. -/
theorem card_cube_one_quinary_gl_two_le :
    Nat.card {x : GL (Fin 2) (ZMod 5) // x ^ 3 = 1} ≤ 21 := by
  let f (x : {x : GL (Fin 2) F // x ^ 3 = 1}) : {a : Entries // cubeOneEntries a} :=
    ⟨matrixEntries x.val.val, by
      apply Function.LeftInverse.injective matrixEntries_entriesMatrix
      rw [entriesMatrix_product, entriesMatrix_product, entriesMatrix_matrixEntries, entriesMatrix_one]
      have h := congrArg (fun X : GL (Fin 2) F => X.val) x.property
      simpa only [show (3 : ℕ) = 2 + 1 by rfl, pow_succ _ 2, pow_two,
        Units.val_mul, Units.val_one] using h⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    have he := congrArg (fun z : {a : Entries // cubeOneEntries a} => entriesMatrix z.val) h
    simpa only [f, entriesMatrix_matrixEntries] using he
  exact (Nat.card_le_card_of_injective f hf).trans_eq card_cube_one_entries

end Erdos1160

/-- info: 'Erdos1160.card_cube_one_quinary_gl_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cube_one_quinary_gl_two_le
