module

public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {R M W W' : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- Surjective maps with the same kernel induce an equivalence between their targets. -/
theorem exists_linearEquiv_of_same_kernel (f : M →ₗ[R] W) (g : M →ₗ[R] W')
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hker : f.ker = g.ker) :
    ∃ B : W ≃ₗ[R] W', ∀ x, B (f x) = g x := by
  let B := (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq f.ker g.ker hker).trans (g.quotKerEquivOfSurjective hg))
  refine ⟨B, fun x => ?_⟩
  simp only [B, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- A domain automorphism descends to the target of a surjection precisely
when it preserves the kernel. -/
theorem exists_linearEquiv_lift_iff (f : M →ₗ[R] W) (hf : Function.Surjective f)
    (A : M ≃ₗ[R] M) :
    (∃ B : W ≃ₗ[R] W, ∀ x, B (f x) = f (A x)) ↔ f.ker.map A.toLinearMap = f.ker := by
  constructor
  · rintro ⟨B, hB⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply LinearMap.mem_ker.mpr
      change f (A x) = 0
      rw [← hB x, LinearMap.mem_ker.mp hx, map_zero]
    · intro hy
      obtain ⟨x, rfl⟩ := A.surjective y
      refine ⟨x, LinearMap.mem_ker.mpr ?_, rfl⟩
      apply B.injective
      rw [hB, LinearMap.mem_ker.mp hy, map_zero]
  · intro hK
    have hk : f.ker = (f.comp A.toLinearMap).ker := by
      ext x
      change x ∈ f.ker ↔ A x ∈ f.ker
      constructor
      · intro hx
        have hm : A x ∈ f.ker.map A.toLinearMap := ⟨x, hx, rfl⟩
        exact hK ▸ hm
      · intro hx
        have hm : A x ∈ f.ker.map A.toLinearMap := hK.symm ▸ hx
        obtain ⟨z, hz, hzx⟩ := hm
        have he : z = x := A.injective hzx
        exact he ▸ hz
    have hg : Function.Surjective (f.comp A.toLinearMap) := hf.comp A.surjective
    exact exists_linearEquiv_of_same_kernel f (f.comp A.toLinearMap) hf hg hk

/-- The two-sided stabilizer of a surjective linear map projects bijectively
onto the domain automorphisms that preserve its kernel. -/
noncomputable def linearStabilizerEquivInvariantKernel (f : M →ₗ[R] W)
    (hf : Function.Surjective f) :
    {AB : (M ≃ₗ[R] M) × (W ≃ₗ[R] W) // ∀ x, AB.2 (f x) = f (AB.1 x)} ≃
      {A : M ≃ₗ[R] M // f.ker.map A.toLinearMap = f.ker} := by
  let project (AB : {AB : (M ≃ₗ[R] M) × (W ≃ₗ[R] W) // ∀ x, AB.2 (f x) = f (AB.1 x)}) :
      {A : M ≃ₗ[R] M // f.ker.map A.toLinearMap = f.ker} :=
    ⟨AB.val.1, (exists_linearEquiv_lift_iff f hf _).mp ⟨AB.val.2, AB.property⟩⟩
  apply Equiv.ofBijective project
  constructor
  · rintro ⟨⟨A, B⟩, hB⟩ ⟨⟨A', B'⟩, hB'⟩ hp
    have hA : A = A' := congrArg Subtype.val hp
    subst A'
    apply Subtype.ext
    change (A, B) = (A, B')
    apply Prod.ext
    · rfl
    · apply LinearEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := hf y
      exact (hB x).trans (hB' x).symm
  · intro A
    obtain ⟨B, hB⟩ := (exists_linearEquiv_lift_iff f hf A.val).mpr A.property
    exact ⟨⟨(A.val, B), hB⟩, Subtype.ext rfl⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.linearStabilizerEquivInvariantKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.linearStabilizerEquivInvariantKernel
