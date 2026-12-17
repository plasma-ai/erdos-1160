module

public import Erdos1160.HigmanQuadraticSpectralBound
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

/-- The largest eigenspace of the quadratic action over the algebraic closure
has dimension at most `d * (s + 1) / 2`. -/
theorem two_mul_finrank_quadraticEigenspace_le [Fact (Nat.Prime 2)] {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) (μ : AlgebraicClosure (ZMod 2)) :
    let K := AlgebraicClosure (ZMod 2)
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    let s := max f ((d - f) / 2)
    2 * Module.finrank K (Module.End.eigenspace ((quadraticCoordinateEquiv A).toLinearMap.baseChange K) μ) ≤
      d * (s + 1) := by
  let K := AlgebraicClosure (ZMod 2)
  let V := Fin d → ZMod 2
  let VE := ScalarExtendedBinarySpace K d
  let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let s := max f ((d - f) / 2)
  let P := A.toAddMonoidHom.toZModLinearMap 2
  let Q := A.symm.toAddMonoidHom.toZModLinearMap 2
  have hPQ : P.comp Q = LinearMap.id := LinearMap.ext fun v => A.apply_symm_apply v
  have hQP : Q.comp P = LinearMap.id := LinearMap.ext fun v => A.symm_apply_apply v
  have hbase (u v : V →ₗ[ZMod 2] V) (h : u.comp v = LinearMap.id) :
      (u.baseChange K).comp (v.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  let B : VE ≃ₗ[K] VE := LinearEquiv.ofLinearMap (P.baseChange K) (Q.baseChange K)
    (hbase P Q hPQ) (hbase Q P hQP)
  have hcap (q : K) : Module.finrank K (Module.End.eigenspace B.toLinearMap q) ≤ s := by
    change Module.finrank K (Module.End.eigenspace (P.baseChange K) q) ≤ s
    by_cases hq : q = 1
    · subst q
      exact (finrank_binaryAutomorphism_baseChange_eigenspace_one K A).le.trans (le_max_left _ _)
    · exact (finrank_binaryAutomorphism_baseChange_eigenspace_le_half_nonfixed A q hq).trans
        (le_max_right _ _)
  let b := (Pi.basisFun (ZMod 2) (Fin d)).baseChange K
  let : Module.Finite K VE := Module.Finite.of_basis b
  have hdim : Module.finrank K VE = d := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsym := two_mul_finrank_symmetricEigenspace_le B μ s hcap
  rw [hdim] at hsym
  let X := Module.End.eigenspace ((quadraticCoordinateEquiv A).toLinearMap.baseChange K) μ
  let Y := symmetricEigenspace B μ
  let hfinite : Module.Finite K (VE ⊗[K] VE) := Module.Finite.of_basis (b.tensorProduct b)
  let : IsNoetherian K (VE ⊗[K] VE) := (IsNoetherian.iff_fg (K := K) (V := VE ⊗[K] VE)).mpr hfinite
  let : Module.Finite K Y := Module.Finite.of_injective Y.subtype Y.injective_subtype
  let G := quadraticTensorBaseChange K d
  have hG (u : X) : G u.val ∈ Y := by
    apply (mem_symmetricEigenspace_iff B μ _).mpr
    refine ⟨?_, swap_quadraticTensorBaseChange K d u.val⟩
    have hu := Module.End.mem_eigenspace_iff.mp u.property
    have he := LinearMap.congr_fun (quadraticTensorBaseChange_comp_equiv K A) u.val
    change G (((quadraticCoordinateEquiv A).toLinearMap.baseChange K) u.val) =
      TensorProduct.congr B B (G u.val) at he
    rw [hu, map_smul] at he
    exact he.symm
  let H := (G.comp X.subtype).codRestrict Y hG
  have hHi : Function.Injective H := fun _ _ h => Subtype.ext <|
    quadraticTensorBaseChange_injective K d (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hHi
  exact (Nat.mul_le_mul_left 2 hle).trans hsym

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.two_mul_finrank_quadraticEigenspace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.two_mul_finrank_quadraticEigenspace_le
