module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

open Polynomial Submodule
open scoped DirectSum

namespace Erdos1160.Higman

universe u v

/-- Over an algebraically closed field, the polynomial module of an
endomorphism decomposes into cyclic modules supported at single scalars. -/
theorem exists_primaryCyclic_decomposition {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A : V →ₗ[K] V) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → K) (e : ι → ℕ),
      Nonempty (Module.AEval' A ≃ₗ[K[X]] ⨁ i : ι, K[X] ⧸ K[X] ∙ (X - C (a i)) ^ e i) := by
  obtain ⟨ι, hι, p, hp, e, ⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional K V A)
  have hroot (i : ι) : ∃ a : K, Associated (p i) (X - C a) := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (p i) (degree_pos_of_irreducible (hp i)).ne'
    exact ⟨a, ((irreducible_X_sub_C a).associated_of_dvd (hp i) (dvd_iff_isRoot.mpr ha)).symm⟩
  let a (i : ι) := (hroot i).choose
  have ha (i : ι) : Associated (p i) (X - C (a i)) := (hroot i).choose_spec
  have hspan (i : ι) : (K[X] ∙ p i ^ e i) = (K[X] ∙ (X - C (a i)) ^ e i) :=
    Ideal.span_singleton_eq_span_singleton.mpr (ha i).pow_pow
  exact ⟨ι, hι, a, e, ⟨E.trans (DFinsupp.mapRange.linearEquiv fun i =>
    Submodule.quotEquivOfEq _ _ (hspan i))⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_primaryCyclic_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_primaryCyclic_decomposition
