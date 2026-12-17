module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module.End

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- An invertible semilinear map commuting with an endomorphism carries each
eigenspace to the space for its conjugate eigenvalue. -/
theorem map_eigenspace_eq_of_semilinear_commutes (A : Module.End E V) (σ : E ≃+* E)
    [RingHomInvPair σ.toRingHom σ.symm.toRingHom]
    [RingHomInvPair σ.symm.toRingHom σ.toRingHom]
    (S : V ≃ₛₗ[σ.toRingHom] V) (hS : ∀ v, A (S v) = S (A v)) (μ : E) :
    (A.eigenspace μ).map S.toLinearMap = A.eigenspace (σ μ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ A.eigenspace μ at hx
    change S x ∈ A.eigenspace (σ μ)
    rw [mem_eigenspace_iff] at hx ⊢
    change A (S x) = σ μ • S x
    rw [hS, hx, S.map_smulₛₗ]
    rfl
  · intro hy
    let x := S.symm y
    have hxy : S x = y := S.apply_symm_apply y
    refine ⟨x, mem_eigenspace_iff.mpr (S.injective ?_), hxy⟩
    rw [← hS, S.map_smulₛₗ, hxy]
    exact mem_eigenspace_iff.mp hy

/-- The conjugate eigenspaces of a commuting semilinear equivalence have equal dimensions. -/
theorem finrank_eigenspace_eq_of_semilinear_commutes (A : Module.End E V) (σ : E ≃+* E)
    [RingHomInvPair σ.toRingHom σ.symm.toRingHom]
    [RingHomInvPair σ.symm.toRingHom σ.toRingHom]
    (S : V ≃ₛₗ[σ.toRingHom] V) (hS : ∀ v, A (S v) = S (A v)) (μ : E) :
    Module.finrank E (A.eigenspace μ) = Module.finrank E (A.eigenspace (σ μ)) := by
  let e := S.submoduleMap (A.eigenspace μ)
  have h := rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective (fun r x => e.map_smulₛₗ r x)
  change Module.rank E (A.eigenspace μ) =
    Module.rank E ((A.eigenspace μ).map S.toLinearMap) at h
  rw [map_eigenspace_eq_of_semilinear_commutes A σ S hS μ] at h
  exact congrArg Cardinal.toNat h

private theorem finrank_three_eigenspaces_le [Module.Finite E V] (A : Module.End E V)
    {α μ ν : E} (hαμ : α ≠ μ) (hαν : α ≠ ν) (hμν : μ ≠ ν) :
    Module.finrank E (A.eigenspace α) + Module.finrank E (A.eigenspace μ) +
      Module.finrank E (A.eigenspace ν) ≤ Module.finrank E V := by
  have h₁ : Disjoint (A.eigenspace μ) (A.eigenspace ν) :=
    A.eigenspaces_iSupIndep.pairwiseDisjoint hμν
  have h₂ : Disjoint (A.eigenspace α) (A.eigenspace μ ⊔ A.eigenspace ν) := by
    have hα : α ∉ ({μ, ν} : Set E) := by simp [hαμ, hαν]
    refine (A.eigenspaces_iSupIndep.disjoint_biSup hα).mono_right (sup_le ?_ ?_)
    · exact le_iSup₂ (f := fun i (_ : i ∈ ({μ, ν} : Set E)) => A.eigenspace i) μ (by simp)
    · exact le_iSup₂ (f := fun i (_ : i ∈ ({μ, ν} : Set E)) => A.eigenspace i) ν (by simp)
  have hsum := Submodule.finrank_add_finrank_le_of_disjoint h₂
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (A.eigenspace μ) (A.eigenspace ν)
  rw [h₁.eq_bot, finrank_bot, add_zero] at hsup
  omega

/-- If a Frobenius semilinear equivalence commutes with an invertible endomorphism,
each nontrivial eigenspace has dimension at most half of the nonfixed dimension. -/
theorem finrank_eigenspace_le_half_nonfixed_of_frobenius [Module.Finite E V]
    (A : Module.End E V) (σ : E ≃+* E) (hσ : ∀ x, σ x = x ^ 2)
    [RingHomInvPair σ.toRingHom σ.symm.toRingHom]
    [RingHomInvPair σ.symm.toRingHom σ.toRingHom]
    (S : V ≃ₛₗ[σ.toRingHom] V) (hS : ∀ v, A (S v) = S (A v))
    (hA : Function.Injective A) (μ : E) (hμ1 : μ ≠ 1) :
    Module.finrank E (A.eigenspace μ) ≤
      (Module.finrank E V - Module.finrank E (A.eigenspace 1)) / 2 := by
  by_cases hμ0 : μ = 0
  · rw [hμ0, eigenspace_zero, LinearMap.ker_eq_bot.mpr hA, finrank_bot]
    exact Nat.zero_le _
  have hμσ : μ ≠ σ μ := by
    intro h
    have h' : μ * (μ - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, ← hσ, ← h, sub_self]
    exact (mul_eq_zero.mp h').elim hμ0 (fun h => hμ1 (sub_eq_zero.mp h))
  have hσ1 : σ μ ≠ 1 := fun h => hμ1 (σ.injective (h.trans (map_one σ).symm))
  have hsum := finrank_three_eigenspaces_le A hμ1.symm hσ1.symm hμσ
  rw [← finrank_eigenspace_eq_of_semilinear_commutes A σ S hS μ] at hsum
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_eigenspace_eq_of_semilinear_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_eigenspace_eq_of_semilinear_commutes

/-- info: 'Erdos1160.Higman.finrank_eigenspace_le_half_nonfixed_of_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_eigenspace_le_half_nonfixed_of_frobenius
