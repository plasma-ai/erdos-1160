module

public import Erdos1160.HigmanTensorBlockSum

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem mem_symmetricEigenspace_iff (A : V ≃ₗ[K] V) (μ : K) (z : V ⊗[K] V) :
    z ∈ symmetricEigenspace A μ ↔
      TensorProduct.congr A A z = μ • z ∧ TensorProduct.comm K V V z = z := by
  simp only [symmetricEigenspace, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, LinearEquiv.coe_coe, sub_eq_zero]

/-- Conjugating the original operators preserves the dimension of the
swap-fixed eigenspaces of their tensor squares. -/
theorem finrank_symmetricEigenspace_eq_of_conjugacy
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (μ : K) (e : V ≃ₗ[K] W)
    (he : ∀ x, e (A x) = B (e x)) :
    Module.finrank K (symmetricEigenspace A μ) = Module.finrank K (symmetricEigenspace B μ) := by
  let X := TensorProduct.congr e e
  have ht (z : V ⊗[K] V) : X (TensorProduct.congr A A z) = TensorProduct.congr B B (X z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [X, TensorProduct.congr_tmul, he]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hs (z : V ⊗[K] V) : X (TensorProduct.comm K V V z) = TensorProduct.comm K W W (X z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [X, TensorProduct.comm_tmul, TensorProduct.congr_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hm (z : V ⊗[K] V) : X z ∈ symmetricEigenspace B μ ↔ z ∈ symmetricEigenspace A μ := by
    rw [mem_symmetricEigenspace_iff, mem_symmetricEigenspace_iff, ← ht, ← hs, ← map_smul]
    exact and_congr X.injective.eq_iff X.injective.eq_iff
  have hmap : (symmetricEigenspace A μ).map X.toLinearMap = symmetricEigenspace B μ := by
    ext z
    change (∃ x ∈ symmetricEigenspace A μ, X x = z) ↔ z ∈ symmetricEigenspace B μ
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hm x).mpr hx
    · obtain ⟨x, rfl⟩ := X.surjective z
      intro hx
      exact ⟨x, (hm x).mp hx, rfl⟩
  rw [← X.finrank_map_eq (symmetricEigenspace A μ), hmap]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_symmetricEigenspace_eq_of_conjugacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_symmetricEigenspace_eq_of_conjugacy
