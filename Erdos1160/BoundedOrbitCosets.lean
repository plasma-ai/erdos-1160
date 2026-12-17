module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # Coset actions indexed by bounded orbit multiplicities -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

abbrev BoundedOrbitSpace {A : Type*} [Group A] {k b : ℕ} (H : Fin k → Subgroup A)
    (v : Fin k → Fin (b+1)) := Σ j : (Σ i : Fin k, Fin (v i).val), A ⧸ H j.1

theorem exists_bounded_orbit_cosets {A X : Type*} [Group A] [Finite X] [MulAction A X]
    {k b : ℕ} (H : Fin k → Subgroup A) (hcount : Nat.card (orbitRel.Quotient A X) ≤ b)
    (pick : ∀ o : orbitRel.Quotient A X, ∃ (i : Fin k) (x : X),
      Quotient.mk'' x = o ∧ H i = stabilizer A x) :
    ∃ (v : Fin k → Fin (b+1)) (e : BoundedOrbitSpace H v ≃ X),
      ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let Ω := orbitRel.Quotient A X
  choose tag pt hpt hrow using pick
  let F (i : Fin k) := {o : Ω // tag o = i}
  let v (i : Fin k) : Fin (b + 1) := ⟨Nat.card (F i), Nat.lt_succ_of_le
    ((Nat.card_le_card_of_injective (fun o : F i => o.val) Subtype.val_injective).trans hcount)⟩
  let rep : (Σ i : Fin k, Fin (v i)) ≃ Ω :=
    (Equiv.sigmaCongrRight (fun i => (Finite.equivFin (F i)).symm)).trans (Equiv.sigmaFiberEquiv tag)
  have hK (j : Σ i : Fin k, Fin (v i)) : H j.1 = stabilizer A (pt (rep j)) := by
    exact ((Finite.equivFin (F j.1)).symm j.2).property ▸ hrow (rep j)
  let eqv (H K : Subgroup A) (h : H = K) : (A ⧸ H) ≃ (A ⧸ K) := h ▸ Equiv.refl _
  have comm (H K : Subgroup A) (h : H = K) (a : A) (q : A ⧸ H) :
      eqv H K h (a • q) = a • eqv H K h q := by subst K; rfl
  let e := (Equiv.sigmaCongr rep (fun j => eqv _ _ (hK j))).trans
    (selfEquivSigmaOrbitsQuotientStabilizer' A X hpt).symm
  refine ⟨v,e,fun a ⟨j,q⟩ => ?_⟩
  change ofQuotientStabilizer A (pt (rep j)) (eqv _ _ (hK j) (a • q)) =
    a • ofQuotientStabilizer A (pt (rep j)) (eqv _ _ (hK j) q)
  rw [comm,ofQuotientStabilizer_smul]

end Erdos1160
