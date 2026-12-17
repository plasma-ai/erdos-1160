module

public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.MarkedBinaryCharacter
public import Erdos1160.OrderThreeExtensionCount
import Erdos1160.RankSevenFrattiniAction

/-!
# Marked lifts for an extension with binary quotient

Changing the quotient basis preserves the prescribed kernel action and
normalizes the character recorded on the lifts.
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

/-- The normalized character is realized by a bijective ordered-word chart
whose lifts keep the original action on the kernel. -/
theorem exists_marked_binary_extension_lifts {N E : Type*} [CommGroup N] [Group E]
    {d : ℕ} (S : GroupExtension N E (Multiplicative (Fin d → ZMod 2))) (k : Fin d)
    (χ : Multiplicative (Fin d → ZMod 2) →* Multiplicative (ZMod 2))
    (hpassive : ∀ i, k ≤ i →
      S.quotientActionOfCommKernel (Multiplicative.ofAdd (Pi.single i 1)) = 1) :
    ∃ (T : GroupExtension N E (Multiplicative (Fin d → ZMod 2))) (x : Fin d → E)
      (mark : (Fin k.val → ZMod 2) ⊕ Unit),
      Function.Bijective (elementaryExtensionWord T x) ∧
      (∀ z, χ (S.rightHom (T.inl z)) = 1) ∧
      (∀ i, T.conjAct (x i) = S.quotientActionOfCommKernel (Multiplicative.ofAdd (Pi.single i 1))) ∧
      ∀ i, χ (S.rightHom (x i)) = Multiplicative.ofAdd (markedBinaryCharacterValues k mark i) := by
  let χₗ := (AddMonoidHom.toMultiplicative.symm χ).toZModLinearMap 2
  obtain ⟨e, mark, hact, hχ⟩ :=
    exists_marked_binary_action_coordinates k S.quotientActionOfCommKernel χₗ hpassive
  let w := e.toAddEquiv.toMultiplicative
  let basis (i : Fin d) : Multiplicative (Fin d → ZMod 2) := Multiplicative.ofAdd (Pi.single i 1)
  choose x hx using fun i => S.rightHom_surjective (w (basis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin d) : T.rightHom (x i) = basis i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨T, x, mark, elementaryExtensionWord_bijective_of_binary_lifts T x hT, ?_, ?_, ?_⟩
  · intro z
    change χ (S.rightHom (S.inl z)) = 1
    rw [S.rightHom_inl, map_one]
  · intro i
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
      MonoidHom.comp_apply, hx i]
    exact hact i
  · intro i
    rw [hx i]
    exact congrArg Multiplicative.ofAdd (hχ i)

end Erdos1160

/-- info: 'Erdos1160.exists_marked_binary_extension_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_marked_binary_extension_lifts
