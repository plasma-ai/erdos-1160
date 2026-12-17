module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Artinian.Module

/-!
# Finite censuses of simple quotients and irreducible representations
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace Erdos1160

/-- Every simple quotient of a finite-dimensional module is represented by
one of at most its dimension many simple modules. -/
theorem exists_simple_quotient_module_census
    (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    (M : Type w) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [Module.Finite k M] :
    ∃ n : ℕ, n ≤ Module.finrank k M ∧ ∃ T : Fin n → ModuleCat.{w} A,
      (∀ i, IsSimpleModule A (T i)) ∧
        ∀ (V : ModuleCat.{w} A), IsSimpleModule A V →
          ∀ f : M →ₗ[A] V, Function.Surjective f →
            ∃ i, Nonempty (T i ≃ₗ[A] V) := by
  classical
  induction hd : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | h d ih =>
    rcases subsingleton_or_nontrivial M with hM | hM
    · let : Subsingleton M := hM
      refine ⟨0, Nat.zero_le _, Fin.elim0, fun i => i.elim0, ?_⟩
      intro V hV f hf
      let : IsSimpleModule A V := hV
      exact ((not_nontrivial_iff_subsingleton.mpr hf.subsingleton)
        (IsSimpleModule.nontrivial A V)).elim
    · let : Nontrivial M := hM
      let : IsArtinian A M := isArtinian_of_tower k inferInstance
      obtain ⟨S, hS⟩ := IsAtomic.exists_atom (α := Submodule A M)
      let : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
      let : Nontrivial (S.restrictScalars k) := IsSimpleModule.nontrivial A S
      let r := Module.finrank k (M ⧸ S)
      have hdim := (S.restrictScalars k).finrank_quotient_add_finrank
      change r + Module.finrank k S = Module.finrank k M at hdim
      have hSpos : 0 < Module.finrank k S :=
        Module.finrank_pos (R := k) (M := S.restrictScalars k)
      have hr : r < d := by omega
      obtain ⟨n, hn, T, hT, hcover⟩ := ih r hr (M := M ⧸ S) rfl
      let U : Fin (n + 1) → ModuleCat.{w} A := Fin.cons (ModuleCat.of A S) T
      have hUzero : U 0 = ModuleCat.of A S := Fin.cons_zero _ _
      have hUsucc (j : Fin n) : U j.succ = T j := Fin.cons_succ _ _ _
      refine ⟨n + 1, by omega, U, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hUzero]
          exact inferInstanceAs (IsSimpleModule A S)
        · rw [hUsucc]
          exact hT j
      · intro V hV f hf
        let : IsSimpleModule A V := hV
        by_cases hz : f.comp S.subtype = 0
        · have hSker : S ≤ LinearMap.ker f := by
            intro x hx
            change f x = 0
            exact DFunLike.congr_fun hz (⟨x, hx⟩ : S)
          have hg : Function.Surjective (S.liftQ f hSker) := by
            intro x
            obtain ⟨y, hy⟩ := hf x
            exact ⟨Submodule.Quotient.mk y, by rw [Submodule.liftQ_apply, hy]⟩
          obtain ⟨j, hj⟩ := hcover V hV (S.liftQ f hSker) hg
          exact ⟨j.succ, hUsucc j ▸ hj⟩
        · have e : S ≃ₗ[A] V :=
            LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hz)
          refine ⟨0, ?_⟩
          rw [hUzero]
          exact ⟨e⟩

/-- A simple module of a finite-dimensional algebra is a quotient of its
regular module, so the algebra dimension bounds the census. -/
theorem exists_simple_module_census
    (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] :
    ∃ n : ℕ, n ≤ Module.finrank k A ∧ ∃ T : Fin n → ModuleCat.{v} A,
      (∀ i, IsSimpleModule A (T i)) ∧
        ∀ (V : ModuleCat.{v} A), IsSimpleModule A V → ∃ i, Nonempty (T i ≃ₗ[A] V) := by
  obtain ⟨n, hn, T, hT, hcover⟩ := exists_simple_quotient_module_census k A A
  refine ⟨n, hn, T, hT, ?_⟩
  intro V hV
  let : IsSimpleModule A V := hV
  let : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hcover V hV (LinearMap.toSpanSingleton A V v)
    (IsSimpleModule.toSpanSingleton_surjective A hv)

open scoped MonoidAlgebra

/-- The regular representation gives at most `Nat.card G` simple group-algebra
modules up to isomorphism. The field can have arbitrary characteristic. -/
theorem exists_simple_group_algebra_module_census
    (k G : Type u) [Field k] [Group G] [Finite G] :
    ∃ n : ℕ, n ≤ Nat.card G ∧ ∃ T : Fin n → ModuleCat.{u} k[G],
      (∀ i, IsSimpleModule k[G] (T i)) ∧
        ∀ (V : ModuleCat.{u} k[G]), IsSimpleModule k[G] V →
          ∃ i, Nonempty (T i ≃ₗ[k[G]] V) := by
  let : Fintype G := Fintype.ofFinite G
  let b := MonoidAlgebra.basis G k
  let : Module.Finite k k[G] := Module.Finite.of_basis b
  obtain ⟨n, hn, T, hT, hcover⟩ := exists_simple_module_census k k[G]
  have hdim : Module.finrank k k[G] = Nat.card G := by
    rw [Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  exact ⟨n, hn.trans_eq hdim, T, hT, hcover⟩

/-- On a fixed vector space, all irreducible representations can be covered
up to equivalence by at most the order of the acting group many models. -/
theorem exists_irreducible_representation_census
    (k G V : Type u) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V] :
    ∃ n : ℕ, n ≤ Nat.card G ∧ ∃ σ : Fin n → Representation k G V,
      (∀ i, (σ i).IsIrreducible) ∧
        ∀ ρ : Representation k G V, ρ.IsIrreducible →
          ∃ i, Nonempty (ρ.Equiv (σ i)) := by
  classical
  obtain ⟨n, hn, T, _, hcover⟩ := exists_simple_group_algebra_module_census k G
  let I := {i : Fin n // ∃ ρ : Representation k G V,
    ρ.IsIrreducible ∧ Nonempty (T i ≃ₗ[k[G]] ρ.asModule)}
  let : Fintype I := Fintype.ofFinite I
  let j := Fintype.equivFin I
  choose σ hσ hσModel using fun i : I => i.property
  refine ⟨Fintype.card I, ?_, σ ∘ j.symm, fun i => hσ (j.symm i), ?_⟩
  · exact (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans
      (by simpa using hn)
  · intro ρ hρ
    obtain ⟨i, ⟨e⟩⟩ := hcover (ModuleCat.of k[G] ρ.asModule)
      ((Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ)
    let i' : I := ⟨i, ρ, hρ, ⟨e⟩⟩
    obtain ⟨e'⟩ := hσModel i'
    let f := e.symm.trans e'
    let fV : V ≃ₗ[k] V := ρ.asModuleEquiv.symm.trans
      ((f.restrictScalars k).trans (σ i').asModuleEquiv)
    have hEq : Nonempty (ρ.Equiv (σ i')) := by
      refine ⟨Representation.Equiv.mk fV ?_⟩
      intro g
      ext x
      change (σ i').asModuleEquiv (f (ρ.asModuleEquiv.symm (ρ g x))) =
        σ i' g ((σ i').asModuleEquiv (f (ρ.asModuleEquiv.symm x)))
      rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
        Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    exact ⟨j i', by simpa only [Function.comp_apply, j.symm_apply_apply] using hEq⟩

end Erdos1160
