module

public import Erdos1160.HigmanTensorEigenspace
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For a Jordan block in the basis with the ones on the superdiagonal,
the first vector of the dual basis is cyclic under the dual automorphism. -/
theorem dualCyclic_of_jordanBasis {d : ℕ} (A : V ≃ₗ[K] V)
    (b : Module.Basis (Fin (d + 1)) K V) (a : K)
    (h : ∀ i j : Fin (d + 1), b.repr (A (b j)) i =
      (if i = j then a else 0) + if j.val = i.val + 1 then 1 else 0) :
    Submodule.span K (Set.range (fun n : ℕ => (A.dualMap ^ n) (b.dualBasis 0))) = ⊤ := by
  let u := b.dualBasis
  let S := Submodule.span K (Set.range (fun n : ℕ => (A.dualMap ^ n) (u 0)))
  have hstable : S ≤ S.comap A.dualMap.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    apply Submodule.subset_span
    refine ⟨n + 1, ?_⟩
    change (A.dualMap ^ (n + 1)) (u 0) = A.dualMap ((A.dualMap ^ n) (u 0))
    rw [pow_succ', LinearEquiv.mul_apply]
  have hstep (i : Fin d) : A.dualMap (u i.castSucc) = a • u i.castSucc + u i.succ := by
    apply b.ext
    intro j
    have hj : j.val = i.castSucc.val + 1 ↔ i.succ = j := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp only [LinearEquiv.dualMap_apply, u, Module.Basis.dualBasis_apply, h,
      LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, hj]
    simp only [eq_comm (a := j)]
  have hb : ∀ i, u i ∈ S := by
    intro i
    induction i using Fin.induction with
    | zero =>
      apply Submodule.subset_span
      exact ⟨0, by simp⟩
    | succ i ih =>
      have hi : A.dualMap (u i.castSucc) ∈ S := hstable ih
      rw [hstep i] at hi
      exact (S.add_mem_iff_right (S.smul_mem a ih)).mp hi
  change S = ⊤
  apply top_unique
  rw [← u.span_eq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)

/-- Every eigenspace of a tensor product of Jordan blocks has dimension
at most the smaller block size. -/
theorem finrank_jordan_tensor_eigenspace_le_min {W : Type*} [AddCommGroup W] [Module K W]
    {d e : ℕ} (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (μ : K)
    (u : Module.Basis (Fin (d + 1)) K V) (v : Module.Basis (Fin (e + 1)) K W) (a b : K)
    (hA : ∀ i j : Fin (d + 1), u.repr (A (u j)) i =
      (if i = j then a else 0) + if j.val = i.val + 1 then 1 else 0)
    (hB : ∀ i j : Fin (e + 1), v.repr (B (v j)) i =
      (if i = j then b else 0) + if j.val = i.val + 1 then 1 else 0) :
    Module.finrank K (Module.End.eigenspace (TensorProduct.congr A B).toLinearMap μ) ≤
      min (d + 1) (e + 1) := by
  let : Module.Finite K V := Module.Finite.of_basis u
  let : Module.Finite K W := Module.Finite.of_basis v
  simpa only [Module.finrank_eq_card_basis u, Module.finrank_eq_card_basis v, Fintype.card_fin] using
    finrank_tensor_eigenspace_le_min_of_dualsCyclic A B μ (u.dualBasis 0) (v.dualBasis 0)
      (dualCyclic_of_jordanBasis A u a hA) (dualCyclic_of_jordanBasis B v b hB)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.dualCyclic_of_jordanBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.dualCyclic_of_jordanBasis

/-- info: 'Erdos1160.Higman.finrank_jordan_tensor_eigenspace_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_jordan_tensor_eigenspace_le_min
