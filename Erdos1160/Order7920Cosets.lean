module

public import Erdos1160.Order7920LocalAction
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

variable {A : Type*} [Group A] [Finite A]

def row (Q : Sylow 5 A) : Fin 3 → Subgroup A := ![⊤,Q.toSubgroup,⊥]

abbrev Space (Q : Sylow 5 A) (v : Fin 3 → ℕ) :=
  Σ j : (Σ i : Fin 3, Fin (v i)), A ⧸ row Q j.1

theorem exists_cosets {X : Type*} [Finite X] [MulAction A X]
    (ha : Nat.card A = 55) (Q : Sylow 5 A)
    (hc : ∀ x : X, stabilizer A x = ⊤ ∨ Nat.card (stabilizer A x) = 5 ∨ stabilizer A x = ⊥) :
    ∃ (v : Fin 3 → ℕ) (e : Space Q v ≃ X), ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Ω := orbitRel.Quotient A X
  have pick (o : Ω) : ∃ (i : Fin 3) (x : X), Quotient.mk'' x = o ∧ row Q i = stabilizer A x := by
    rcases hc o.out with he | he | he
    · exact ⟨0,o.out,Quotient.out_eq' _,he.symm⟩
    · let S := stabilizer A o.out
      let U := (IsPGroup.of_card (p := 5) (n := 1) (show Nat.card S = 5^1 from he)).toSylow
        (show ¬ 5 ∣ S.index by rw [S.index_eq_card_div,he,ha]; decide)
      obtain ⟨g,hg⟩ := exists_smul_eq A U Q
      refine ⟨1,g • o.out,?_,?_⟩
      · apply Eq.trans _ (Quotient.out_eq' o)
        apply Quotient.sound'
        exact ⟨g,rfl⟩
      · rw [stabilizer_smul_eq_stabilizer_map_conj,← hg]
        rfl
    · exact ⟨2,o.out,Quotient.out_eq' _,he.symm⟩
  choose tag pt hpt hrow using pick
  let F (i : Fin 3) := {o : Ω // tag o = i}
  let v (i : Fin 3) := Nat.card (F i)
  let rep : (Σ i : Fin 3, Fin (v i)) ≃ Ω :=
    (Equiv.sigmaCongrRight (fun i => (Finite.equivFin (F i)).symm)).trans (Equiv.sigmaFiberEquiv tag)
  have hK (j : Σ i : Fin 3, Fin (v i)) : row Q j.1 = stabilizer A (pt (rep j)) := by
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

end Erdos1160.Order7920
