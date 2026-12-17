module

public import Erdos1160.InvolutionConjugacy
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Actions of the group of order two on elementary abelian groups

The dimension of the fixed subspace determines the semidirect product
up to isomorphism. A vector space of dimension `d` therefore yields
at most `d + 1` isomorphism classes.
-/

@[expose] public section

open Module

namespace Erdos1160

local notation "Two" => Multiplicative (ZMod 2)

private def generator : Two := Multiplicative.ofAdd (1 : ZMod 2)

private theorem eq_one_or_generator (x : Two) : x = 1 ∨ x = generator := by
  revert x
  decide +kernel

/-- There are at most `finrank (ZMod p) V + 1` semidirect product types
for actions of the group of order two on a vector space over `ZMod p`. -/
theorem exists_representatives_elementary_two_actions {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ rep : Fin (finrank (ZMod p) V + 1) → (Two →* MulAut (Multiplicative V)),
      ∀ φ : Two →* MulAut (Multiplicative V), ∃ i,
        Nonempty (Multiplicative V ⋊[φ] Two ≃* Multiplicative V ⋊[rep i] Two) := by
  classical
  let Action := Two →* MulAut (Multiplicative V)
  let additive (φ : Action) : V ≃+ V := (φ generator).toAdditive
  let σ (φ : Action) : V ≃ₗ[ZMod p] V :=
    LinearEquiv.ofBijective ((additive φ).toAddMonoidHom.toZModLinearMap p)
      (additive φ).bijective
  have hσ (φ : Action) : Function.Involutive (σ φ) := by
    intro x
    have hsq : φ generator ^ 2 = 1 := by
      rw [← map_pow, show generator ^ 2 = 1 by decide +kernel, map_one]
    have hs : φ generator (φ generator (Multiplicative.ofAdd x)) = Multiplicative.ofAdd x := by
      simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
        congrArg (fun a : MulAut (Multiplicative V) => a (Multiplicative.ofAdd x)) hsq
    exact congrArg Multiplicative.toAdd hs
  let fixed (φ : Action) := End.eigenspace (σ φ).toLinearMap 1
  let index (φ : Action) : Fin (finrank (ZMod p) V + 1) :=
    ⟨finrank (ZMod p) (fixed φ), Nat.lt_succ_of_le (fixed φ).finrank_le⟩
  let rep (i : Fin (finrank (ZMod p) V + 1)) : Action :=
    if h : ∃ φ, index φ = i then h.choose else 1
  refine ⟨rep, fun φ => ⟨index φ, ?_⟩⟩
  have h : ∃ ψ, index ψ = index φ := ⟨φ, rfl⟩
  have hindex : index (rep (index φ)) = index φ := by
    simpa only [rep, dite_eq_left h] using h.choose_spec
  obtain ⟨e, he⟩ := exists_intertwiner_of_involutive_of_finrank_fixed_eq h₂
    (hσ φ) (hσ (rep (index φ))) (congrArg Fin.val hindex.symm)
  refine ⟨SemidirectProduct.congr (φ₁ := φ) (φ₂ := rep (index φ))
    e.toAddEquiv.toMultiplicative (MulEquiv.refl Two) ?_⟩
  intro c
  rcases eq_one_or_generator c with rfl | rfl
  · ext x
    simp
  · ext x
    exact congrArg Multiplicative.ofAdd (he (Multiplicative.toAdd x))

/-- At most three semidirect product types arise from an action on the
two-dimensional elementary abelian group of odd prime exponent. -/
theorem exists_representatives_plane_two_actions {p : ℕ} [Fact p.Prime]
    (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ rep : Fin 3 → (Two →* MulAut (Multiplicative (ZMod p × ZMod p))),
      ∀ φ : Two →* MulAut (Multiplicative (ZMod p × ZMod p)), ∃ i,
        Nonempty (Multiplicative (ZMod p × ZMod p) ⋊[φ] Two ≃*
          Multiplicative (ZMod p × ZMod p) ⋊[rep i] Two) := by
  have hr : finrank (ZMod p) (ZMod p × ZMod p) = 2 := by simp [finrank_prod]
  have h := exists_representatives_elementary_two_actions (V := ZMod p × ZMod p) h₂
  rw [hr] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.exists_representatives_plane_two_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_plane_two_actions
