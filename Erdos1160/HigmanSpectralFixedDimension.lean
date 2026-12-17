module

public import Erdos1160.HigmanSpectralMatrix
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem rank_mapMatrix_eq {K L : Type*} [Field K] [Field L]
    {d : ℕ} (c : K →+* L) (A : Matrix (Fin d) (Fin d) K) :
    (c.mapMatrix A).rank = A.rank := by
  classical
  obtain ⟨B, C, e, hB, hC, h⟩ := A.exists_rank_normal_form
  let w : Fin A.rank ⊕ Fin (Fintype.card (Fin d) - A.rank) → K :=
    Sum.elim (fun _ => 1) (fun _ => 0)
  have hn : B * A * C = (Matrix.diagonal w).submatrix e e := by
    rw [h, ← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal]
  have hmap : c.mapMatrix ((Matrix.diagonal w).submatrix e e) =
      (Matrix.diagonal (fun i => c (w i))).submatrix e e := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply, apply_ite c, map_zero]
  have hBdet := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hCdet := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hBdet' := (Matrix.isUnit_iff_isUnit_det _).mp (hB.map c.mapMatrix)
  have hCdet' := (Matrix.isUnit_iff_isUnit_det _).mp (hC.map c.mapMatrix)
  calc
    (c.mapMatrix A).rank = ((c.mapMatrix B * c.mapMatrix A) * c.mapMatrix C).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hCdet',
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hBdet']
    _ = ((Matrix.diagonal (fun i => c (w i))).submatrix e e).rank := by
      rw [← map_mul, ← map_mul, hn, hmap]
    _ = (Matrix.diagonal (fun i => c (w i))).rank := Matrix.rank_submatrix _ e e
    _ = (Matrix.diagonal w).rank := by
      rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => map_ne_zero_iff c c.injective)
    _ = ((Matrix.diagonal w).submatrix e e).rank := (Matrix.rank_submatrix _ e e).symm
    _ = A.rank := by
      rw [← hn, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hCdet,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hBdet]

/-- The dimension of the fixed space is unchanged when a binary matrix is extended. -/
theorem binaryMatrixEnd_finrank_eigenspace_one (E : Type*) [Field E] [CharP E 2]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Module.finrank E ((binaryMatrixEnd E A).eigenspace 1) =
      Module.finrank (ZMod 2) (Module.End.eigenspace A.mulVecLin 1) := by
  let c : ZMod 2 →+* E := ZMod.castHom dvd_rfl E
  have hE : (c.mapMatrix (A - 1)).mulVecLin = binaryMatrixEnd E A - 1 := by
    change Matrix.toLinAlgEquiv' (c.mapMatrix (A - 1)) =
      Matrix.toLinAlgEquiv' (c.mapMatrix A) - 1
    simp only [map_sub, map_one]
  have hA : (A - 1).mulVecLin = A.mulVecLin - 1 := by
    change Matrix.toLinAlgEquiv' (A - 1) = Matrix.toLinAlgEquiv' A - 1
    simp only [map_sub, map_one]
  have h₀ := (A - 1).mulVecLin.finrank_range_add_finrank_ker
  have h₁ := (c.mapMatrix (A - 1)).mulVecLin.finrank_range_add_finrank_ker
  change (A - 1).rank + Module.finrank (ZMod 2) (A - 1).mulVecLin.ker =
    Module.finrank (ZMod 2) (Fin d → ZMod 2) at h₀
  change (c.mapMatrix (A - 1)).rank + Module.finrank E (c.mapMatrix (A - 1)).mulVecLin.ker =
    Module.finrank E (Fin d → E) at h₁
  rw [Module.finrank_fintype_fun_eq_card] at h₀ h₁
  rw [rank_mapMatrix_eq, hE] at h₁
  rw [hA] at h₀
  rw [Module.End.eigenspace_def (f := binaryMatrixEnd E A) (μ := 1),
    Module.End.eigenspace_def (f := A.mulVecLin) (μ := 1), one_smul, one_smul]
  omega

/-- The matrix of an additive automorphism in the standard binary basis. -/
noncomputable def binaryAutomorphismMatrix {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    Matrix (Fin d) (Fin d) (ZMod 2) :=
  (A.toAddMonoidHom.toZModLinearMap 2).toMatrix'

theorem binaryAutomorphismMatrix_isUnit {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    IsUnit (binaryAutomorphismMatrix A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Matrix.toLin' (binaryAutomorphismMatrix A))
  rw [binaryAutomorphismMatrix, Matrix.toLin'_toMatrix']
  exact A.injective

/-- The scalar-extended fixed space has the dimension of the original binary fixed space. -/
theorem binaryAutomorphismMatrix_finrank_eigenspace_one (E : Type*) [Field E] [CharP E 2]
    {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    Module.finrank E ((binaryMatrixEnd E (binaryAutomorphismMatrix A)).eigenspace 1) =
      Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker := by
  rw [binaryMatrixEnd_finrank_eigenspace_one,
    Module.End.eigenspace_def (f := (binaryAutomorphismMatrix A).mulVecLin) (μ := 1),
    one_smul, ← Matrix.toLin'_apply', binaryAutomorphismMatrix, Matrix.toLin'_toMatrix',
    Module.End.one_eq_id]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binaryMatrixEnd_finrank_eigenspace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryMatrixEnd_finrank_eigenspace_one

/-- info: 'Erdos1160.Higman.binaryAutomorphismMatrix_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryAutomorphismMatrix_isUnit

/-- info: 'Erdos1160.Higman.binaryAutomorphismMatrix_finrank_eigenspace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryAutomorphismMatrix_finrank_eigenspace_one
