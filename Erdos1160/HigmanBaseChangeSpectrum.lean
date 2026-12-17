module

public import Erdos1160.HigmanBinaryAutomorphismSpectrum
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module.End

variable (E : Type*) [Field E] [CharP E 2] [Algebra (ZMod 2) E]

/-- In the standard tensor coordinates, base change is the scalar-extended matrix. -/
theorem binaryAutomorphism_baseChange_conj {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    (TensorProduct.piScalarRight (ZMod 2) E E (Fin d)).conj
        ((A.toAddMonoidHom.toZModLinearMap 2).baseChange E) =
      binaryMatrixEnd E (binaryAutomorphismMatrix A) := by
  apply (Pi.basisFun E (Fin d)).ext
  intro j
  ext i
  rw [Pi.basisFun_apply, LinearEquiv.conj_apply_apply,
    TensorProduct.piScalarRight_symm_single, LinearMap.baseChange_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  simp only [binaryMatrixEnd, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, binaryAutomorphismMatrix]
  rw [← Algebra.algebraMap_eq_smul_one]
  exact DFunLike.congr_fun (Subsingleton.elim
    (algebraMap (ZMod 2) E) (ZMod.castHom dvd_rfl E)) _

omit [CharP E 2] [Algebra (ZMod 2) E] in
private theorem finrank_conj_eigenspace {W Z : Type*} [AddCommGroup W] [Module E W]
    [AddCommGroup Z] [Module E Z] (e : W ≃ₗ[E] Z) (T : Module.End E W) (μ : E) :
    Module.finrank E ((e.conj T).eigenspace μ) = Module.finrank E (T.eigenspace μ) := by
  have h : (T.eigenspace μ).map e.toLinearMap = (e.conj T).eigenspace μ := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v ∈ T.eigenspace μ at hv
      change e v ∈ (e.conj T).eigenspace μ
      rw [mem_eigenspace_iff] at hv ⊢
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, hv, map_smul]
    · intro hx
      refine ⟨e.symm x, mem_eigenspace_iff.mpr (e.injective ?_), e.apply_symm_apply x⟩
      simpa only [LinearEquiv.conj_apply_apply, map_smul, e.apply_symm_apply] using
        mem_eigenspace_iff.mp hx
  rw [← h, e.finrank_map_eq]

/-- The tensor base change and the scalar-extended matrix have the same eigenspace dimensions. -/
theorem finrank_binaryAutomorphism_baseChange_eigenspace_eq {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) (μ : E) :
    Module.finrank E (eigenspace ((A.toAddMonoidHom.toZModLinearMap 2).baseChange E) μ) =
      Module.finrank E ((binaryMatrixEnd E (binaryAutomorphismMatrix A)).eigenspace μ) := by
  have h := finrank_conj_eigenspace E (TensorProduct.piScalarRight (ZMod 2) E E (Fin d))
    ((A.toAddMonoidHom.toZModLinearMap 2).baseChange E) μ
  rw [binaryAutomorphism_baseChange_conj E A] at h
  exact h.symm

/-- Base change preserves the fixed-space dimension of a binary automorphism. -/
theorem finrank_binaryAutomorphism_baseChange_eigenspace_one {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) :
    Module.finrank E (eigenspace ((A.toAddMonoidHom.toZModLinearMap 2).baseChange E) 1) =
      Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker := by
  rw [finrank_binaryAutomorphism_baseChange_eigenspace_eq,
    binaryAutomorphismMatrix_finrank_eigenspace_one]

/-- Over the algebraic closure, every nontrivial eigenspace of the base-change
operator has dimension at most half of the original nonfixed dimension. -/
theorem finrank_binaryAutomorphism_baseChange_eigenspace_le_half_nonfixed
    [Fact (Nat.Prime 2)] {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (μ : AlgebraicClosure (ZMod 2)) (hμ : μ ≠ 1) :
    let E := AlgebraicClosure (ZMod 2)
    Module.finrank E (eigenspace ((A.toAddMonoidHom.toZModLinearMap 2).baseChange E) μ) ≤
      (d - Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker) / 2 := by
  dsimp only
  rw [finrank_binaryAutomorphism_baseChange_eigenspace_eq]
  exact finrank_binaryAutomorphismMatrix_eigenspace_le_half_nonfixed A μ hμ

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binaryAutomorphism_baseChange_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binaryAutomorphism_baseChange_conj

/-- info: 'Erdos1160.Higman.finrank_binaryAutomorphism_baseChange_eigenspace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_binaryAutomorphism_baseChange_eigenspace_one

/-- info: 'Erdos1160.Higman.finrank_binaryAutomorphism_baseChange_eigenspace_le_half_nonfixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_binaryAutomorphism_baseChange_eigenspace_le_half_nonfixed
