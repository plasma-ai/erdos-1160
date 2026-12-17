module

public import Erdos1160.HigmanFrobeniusSpectrum
public import Erdos1160.HigmanSpectralMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module.End

/-- Over a perfect field of characteristic two, the nontrivial eigenspaces
of an invertible binary matrix have at most half of its nonfixed dimension. -/
theorem finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed (E : Type*) [Field E]
    [CharP E 2] [ExpChar E 2] [PerfectRing E 2] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (ZMod 2)) (hA : IsUnit A) (μ : E) (hμ : μ ≠ 1) :
    Module.finrank E ((binaryMatrixEnd E A).eigenspace μ) ≤
      (d - Module.finrank E ((binaryMatrixEnd E A).eigenspace 1)) / 2 := by
  let σ := frobeniusEquiv E 2
  let : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ
  let S : (Fin d → E) ≃ₛₗ[σ.toRingHom] (Fin d → E) :=
    { toFun := fun v i => σ (v i)
      invFun := fun v i => σ.symm (v i)
      left_inv := fun v => funext fun i => σ.symm_apply_apply (v i)
      right_inv := fun v => funext fun i => σ.apply_symm_apply (v i)
      map_add' := fun v w => funext fun i => σ.map_add (v i) (w i)
      map_smul' := fun r v => funext fun i => σ.map_mul r (v i) }
  have hS (v : Fin d → E) : binaryMatrixEnd E A (S v) = S (binaryMatrixEnd E A v) :=
    funext (binaryMatrixEnd_apply_frobenius E A v)
  have h := finrank_eigenspace_le_half_nonfixed_of_frobenius
    (binaryMatrixEnd E A) σ (frobeniusEquiv_def E 2) S hS
    (binaryMatrixEnd_injective E hA) μ hμ
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h

theorem finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed_algClosure
    [Fact (Nat.Prime 2)] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (ZMod 2)) (hA : IsUnit A)
    (μ : AlgebraicClosure (ZMod 2)) (hμ : μ ≠ 1) :
    let E := AlgebraicClosure (ZMod 2)
    Module.finrank E ((binaryMatrixEnd E A).eigenspace μ) ≤
      (d - Module.finrank E ((binaryMatrixEnd E A).eigenspace 1)) / 2 := by
  exact finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed _ A hA μ hμ

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed

/-- info: 'Erdos1160.Higman.finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed_algClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed_algClosure
