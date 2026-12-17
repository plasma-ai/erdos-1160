module

public import Erdos1160.RankSixElementaryCyclicAction
public import Erdos1160.RankSevenFrattiniAction
import Mathlib.LinearAlgebra.Pi

/-!
# Permuting the generator coordinates of a binary extension
-/

@[expose] public section

namespace Erdos1160

open GroupExtension

/-- Re-mark the quotient to keep binary lifts standardized after a permutation. -/
theorem exists_remark_rankSixBinaryQuotient_perm {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankSixBinaryQuotient) (x : Fin 6 → E)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (σ : Equiv.Perm (Fin 6)) :
    ∃ T : GroupExtension N E RankSixBinaryQuotient,
      T.inl = S.inl ∧ T.conjAct = S.conjAct ∧
      ∀ i, T.rightHom (x (σ i)) = Multiplicative.ofAdd (Pi.single i 1) := by
  let L := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin 6 => ZMod 2) σ.symm
  let e : RankSixBinaryQuotient ≃* RankSixBinaryQuotient := L.toAddEquiv.toMultiplicative
  refine ⟨remarkExtensionQuotient S e, rfl, remarkExtensionQuotient_conjAct S e, ?_⟩
  intro i
  change e (S.rightHom (x (σ i))) = _
  rw [hx]
  apply Multiplicative.ofAdd.injective.eq_iff.mpr
  funext j
  change (Pi.single (σ i) (1 : ZMod 2) : Fin 6 → ZMod 2) (σ j) =
    (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) j
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (fun h' => h (σ.injective h')), Pi.single_eq_of_ne h]

end Erdos1160

/-- info: 'Erdos1160.exists_remark_rankSixBinaryQuotient_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_remark_rankSixBinaryQuotient_perm
