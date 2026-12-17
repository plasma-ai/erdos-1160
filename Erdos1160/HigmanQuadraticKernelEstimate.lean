module

public import Erdos1160.HigmanBinaryQuadraticSpectralBound
public import Erdos1160.HigmanInvariantKernelEigenspaceBound
public import Erdos1160.HigmanQuadraticConvolutionInterval

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Bound a quadratic fixed-kernel term using eigenspace dimensions over the algebraic closure. -/
theorem card_invariantQuadraticKernel_le_spectral_pow (d k : ℕ) (A : AddAut (Fin d → ZMod 2)) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    let s := max f ((d - f) / 2)
    Nat.card (InvariantQuadraticKernel d k A) ≤ 2 ^ (k * (d * (s + 1) / 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let s := max f ((d - f) / 2)
  let P := quadraticCoordinateEquiv A
  have hcap (μ : K) : Module.finrank K
      (Module.End.eigenspace (P.baseChange (ZMod 2) K _ _).toLinearMap μ) ≤ d * (s + 1) / 2 := by
    have h := two_mul_finrank_quadraticEigenspace_le A μ
    change 2 * Module.finrank K (Module.End.eigenspace (P.toLinearMap.baseChange K) μ) ≤ d * (s + 1) at h
    change Module.finrank K (Module.End.eigenspace (P.toLinearMap.baseChange K) μ) ≤ d * (s + 1) / 2
    omega
  exact card_binary_invariant_quotients_le_pow_of_eigenspace_cap P hcap k

/-- An upper bound depending only on the dimension of the original fixed space. -/
noncomputable def quadraticNonidentityKernelBound (d k f : ℕ) : ℕ :=
  let s := max f ((d - f) / 2)
  min (quadraticConvolutionIntervalBound d k f) (2 ^ (k * (d * (s + 1) / 2)))

/-- Take the sharper of the Gaussian convolution interval and the spectral count. -/
theorem card_invariantQuadraticKernel_le_nonidentity_bound (d k : ℕ)
    (A : AddAut (Fin d → ZMod 2)) (hA : A ≠ AddEquiv.refl _) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    Nat.card (InvariantQuadraticKernel d k A) ≤ quadraticNonidentityKernelBound d k f :=
  le_min (card_invariantQuadraticKernel_le_convolution_interval d k A hA)
    (card_invariantQuadraticKernel_le_spectral_pow d k A)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantQuadraticKernel_le_nonidentity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantQuadraticKernel_le_nonidentity_bound
