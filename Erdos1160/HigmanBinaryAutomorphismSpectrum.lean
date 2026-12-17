module

public import Erdos1160.HigmanBinarySpectrum
public import Erdos1160.HigmanSpectralFixedDimension

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module.End

/-- The nontrivial eigenspace bound written using the fixed dimension of the
original binary automorphism. -/
theorem finrank_binaryAutomorphismMatrix_eigenspace_le_half_nonfixed
    [Fact (Nat.Prime 2)] {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (μ : AlgebraicClosure (ZMod 2)) (hμ : μ ≠ 1) :
    let E := AlgebraicClosure (ZMod 2)
    Module.finrank E ((binaryMatrixEnd E (binaryAutomorphismMatrix A)).eigenspace μ) ≤
      (d - Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker) / 2 := by
  have h := finrank_binaryMatrixEnd_eigenspace_le_half_nonfixed_algClosure
    (binaryAutomorphismMatrix A) (binaryAutomorphismMatrix_isUnit A) μ hμ
  dsimp only at h ⊢
  rw [binaryAutomorphismMatrix_finrank_eigenspace_one (AlgebraicClosure (ZMod 2)) A] at h
  exact h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_binaryAutomorphismMatrix_eigenspace_le_half_nonfixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_binaryAutomorphismMatrix_eigenspace_le_half_nonfixed
