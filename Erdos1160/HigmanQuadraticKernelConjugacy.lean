module

public import Erdos1160.HigmanQuadraticConjugacy
import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem card_invariantQuadraticKernel_le_of_isConj {d : ℕ} (k : ℕ)
    {A B : AddAut (Fin d → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd B)) :
    Nat.card (InvariantQuadraticKernel d k A) ≤ Nat.card (InvariantQuadraticKernel d k B) := by
  obtain ⟨C, hC⟩ := h
  let V := Idx d → ZMod 2
  let E := quadraticCoordinateEquiv (C : Multiplicative (AddAut (Fin d → ZMod 2))).toAdd
  have hE : E * quadraticCoordinateEquiv A = quadraticCoordinateEquiv B * E := by
    have hprod := congrArg (quadraticCoordinateAction d) hC.eq
    simp only [map_mul] at hprod
    exact hprod
  have hcomp : (quadraticCoordinateEquiv B).toLinearMap.comp E.toLinearMap =
      E.toLinearMap.comp (quadraticCoordinateEquiv A).toLinearMap :=
    (congrArg LinearEquiv.toLinearMap hE).symm
  let f (N : InvariantQuadraticKernel d k A) : InvariantQuadraticKernel d k B := by
    refine ⟨N.val.map E.toLinearMap, ?_, ?_⟩
    · rw [← Submodule.map_comp, hcomp, Submodule.map_comp, N.property.1]
    · obtain ⟨e⟩ := N.property.2
      exact ⟨(Submodule.Quotient.equiv _ _ E rfl).symm.trans e⟩
  let : Finite (InvariantQuadraticKernel d k B) :=
    Finite.of_injective (fun N => (N.val : Set V))
      (SetLike.coe_injective.comp Subtype.val_injective)
  apply Nat.card_le_card_of_injective f
  intro N M he
  apply Subtype.ext
  exact Submodule.map_injective_of_injective E.injective (congrArg Subtype.val he)

/-- Conjugate coordinate changes preserve the same number of quadratic kernels. -/
theorem card_invariantQuadraticKernel_eq_of_isConj {d : ℕ} (k : ℕ)
    {A B : AddAut (Fin d → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd B)) :
    Nat.card (InvariantQuadraticKernel d k A) = Nat.card (InvariantQuadraticKernel d k B) :=
  Nat.le_antisymm (card_invariantQuadraticKernel_le_of_isConj k h)
    (card_invariantQuadraticKernel_le_of_isConj k h.symm)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantQuadraticKernel_eq_of_isConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantQuadraticKernel_eq_of_isConj
