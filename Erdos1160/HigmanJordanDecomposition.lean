module

public import Erdos1160.HigmanPositivePrimaryDecomposition
public import Erdos1160.HigmanPrimaryBlockBasis
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

set_option autoImplicit false

open Polynomial Submodule

namespace Erdos1160.Higman

universe u v

/-- The cyclic space of a primary block of size `n + 1`. -/
abbrev PrimaryBlock {K : Type*} [Field K] (a : K) (n : ℕ) :=
  AdjoinRoot ((X - C a) ^ (n + 1))

/-- Multiplication by the image of the polynomial variable on a primary block. -/
noncomputable def primaryBlockOperator {K : Type*} [Field K] (a : K) (n : ℕ) :
    PrimaryBlock a n →ₗ[K] PrimaryBlock a n :=
  Algebra.lsmul K K (PrimaryBlock a n) (AdjoinRoot.root ((X - C a) ^ (n + 1)))

theorem primaryBlockOperator_repr {K : Type*} [Field K] (a : K) (n : ℕ) (i j : Fin (n + 1)) :
    let b := primaryBlockBasis a (n + 1)
    b.repr (primaryBlockOperator a n (b j)) i =
      (if i = j then a else 0) + if j.val = i.val + 1 then 1 else 0 := by
  let b := primaryBlockBasis a (n + 1)
  have h := primaryBlockBasis_root_mul a n
  change b.repr (primaryBlockOperator a n (b j)) i =
    (if i = j then a else 0) + if j.val = i.val + 1 then 1 else 0
  refine Fin.cases ?_ (fun j => ?_) j
  · have h₀ : primaryBlockOperator a n (b 0) = a • b 0 := h.1
    rw [h₀]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      Fin.val_zero, Nat.zero_ne_add_one, ite_false, add_zero, mul_ite, mul_one, mul_zero, eq_comm (a := (0 : Fin (n + 1)))]
  · have h₁ : primaryBlockOperator a n (b j.succ) = a • b j.succ + b j.castSucc := h.2 j
    rw [h₁]
    have hij : j.castSucc = i ↔ j.succ.val = i.val + 1 := by
      simp [Fin.ext_iff]
    simp only [map_add, map_smul, Finsupp.smul_apply, Finsupp.add_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hij, eq_comm (a := j.succ)]

/-- An invertible linear operator over an algebraically closed field is a product
of positive-size Jordan blocks. -/
theorem exists_jordanBlockProduct {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V] (A : V ≃ₗ[K] V) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → K) (n : ι → ℕ)
      (B : ∀ i, PrimaryBlock (a i) (n i) ≃ₗ[K] PrimaryBlock (a i) (n i))
      (E : V ≃ₗ[K] ∀ i, PrimaryBlock (a i) (n i)),
      (∀ v, E (A v) = LinearEquiv.piCongrRight B (E v)) ∧
      (∀ i, (B i).toLinearMap = primaryBlockOperator (a i) (n i)) ∧
      (∀ i, a i ≠ 0) := by
  classical
  obtain ⟨ι, hι, a, n, ⟨L⟩⟩ := exists_positive_primaryCyclic_decomposition A.toLinearMap
  let Q (i : ι) := PrimaryBlock (a i) (n i)
  let J (i : ι) := primaryBlockOperator (a i) (n i)
  let E : V ≃ₗ[K] (∀ i, Q i) := (Module.AEval'.of A.toLinearMap).trans (L.restrictScalars K)
  have hE (v : V) (i : ι) : E (A v) i = J i (E v i) := by
    have h := (congrArg L (Module.AEval'.X_smul_of A.toLinearMap v)).symm.trans
      (L.map_smul (X : K[X]) (Module.AEval'.of A.toLinearMap v))
    exact congrFun h i
  have hJ (i : ι) : Function.Injective (J i) := by
    intro x y hxy
    have hinj := E.injective.comp A.injective
    have h : E.symm (Pi.single i x) = E.symm (Pi.single i y) := by
      apply hinj
      funext j
      change E (A (E.symm (Pi.single i x))) j = E (A (E.symm (Pi.single i y))) j
      rw [hE, hE, E.apply_symm_apply, E.apply_symm_apply]
      by_cases hj : j = i
      · subst j
        simpa using hxy
      · simp [Pi.single_eq_of_ne hj]
    exact Pi.single_injective i (E.symm.injective h)
  let : ∀ i, Module.Finite K (Q i) := fun i => Module.Finite.of_basis (primaryBlockBasis (a i) (n i + 1))
  let B (i : ι) : Q i ≃ₗ[K] Q i := LinearEquiv.ofInjectiveEndo (J i) (hJ i)
  refine ⟨ι, hι, a, n, B, E, fun v => funext (hE v), fun _ => rfl, ?_⟩
  intro i ha
  let b := primaryBlockBasis (a i) (n i + 1)
  have h₀ : J i (b 0) = a i • b 0 := (primaryBlockBasis_root_mul (a i) (n i)).1
  have hz : a i • b 0 = 0 := (congrArg (fun x : K => x • b 0) ha).trans (zero_smul _ _)
  exact b.ne_zero 0 (hJ i (h₀.trans (hz.trans (J i).map_zero.symm)))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_jordanBlockProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_jordanBlockProduct
