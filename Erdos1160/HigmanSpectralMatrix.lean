module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable (E : Type*) [Field E] [CharP E 2]

/-- The scalar extension of a binary matrix, acting on column vectors. -/
noncomputable def binaryMatrixEnd {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Module.End E (Fin d → E) :=
  ((ZMod.castHom dvd_rfl E).mapMatrix A).mulVecLin

/-- Scalar extension of an invertible binary matrix is injective. -/
theorem binaryMatrixEnd_injective {d : ℕ} {A : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hA : IsUnit A) : Function.Injective (binaryMatrixEnd E A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  exact hA.map (ZMod.castHom dvd_rfl E).mapMatrix

/-- Frobenius commutes with the action of a scalar-extended binary matrix. -/
theorem binaryMatrixEnd_apply_frobenius [ExpChar E 2] [PerfectRing E 2]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) (v : Fin d → E) (i : Fin d) :
    binaryMatrixEnd E A (fun j => frobeniusEquiv E 2 (v j)) i =
      frobeniusEquiv E 2 (binaryMatrixEnd E A v i) := by
  let c : ZMod 2 →+* E := ZMod.castHom dvd_rfl E
  have hf (x : ZMod 2) : frobeniusEquiv E 2 (c x) = c x := by
    rw [frobeniusEquiv_def, ← map_pow]
    exact congrArg c ((by decide : ∀ a : ZMod 2, a ^ 2 = a) x)
  change (∑ j, c (A i j) * frobeniusEquiv E 2 (v j)) =
    frobeniusEquiv E 2 (∑ j, c (A i j) * v j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hf]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binaryMatrixEnd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryMatrixEnd_injective

/-- info: 'Erdos1160.Higman.binaryMatrixEnd_apply_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryMatrixEnd_apply_frobenius
