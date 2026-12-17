module

public import Erdos1160.HigmanSimsPaidCurrentSites

import Mathlib.Data.Nat.Choose.Bounds

meta import Lean.Elab.Tactic.Omega

/-!
# Counts of current defining positions for a fixed layout
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {n s : ℕ} {L : SimsWeightChartLayout n 1}

/-- Encode the selected third positions in the full predecessor/core array. -/
private def SimsCurrentSites.fullThirdSelection (P : SimsCurrentSites L s) :
    SimsOrderedSelection (L.layerSize 2 * s) (L.layerSize 3) :=
  ⟨P.sel.val.map ((simsSelectedThirdPositions P.b).orderEmbOfFin rfl).toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp P.sel.property).2⟩⟩

private theorem finite_card_simsCurrentSites :
    Finite (SimsCurrentSites L s) ∧ Nat.card (SimsCurrentSites L s) ≤
      (L.layerSize 1).choose s * (s ^ L.layerSize 2 * (s ^ L.layerSize 2 *
        (L.layerSize 2 * s).choose (L.layerSize 3))) := by
  classical
  let T := SimsOrderedSelection (L.layerSize 1) s × (Fin (L.layerSize 2) → Fin s) ×
    (Fin (L.layerSize 2) → Fin s) × SimsOrderedSelection (L.layerSize 2 * s) (L.layerSize 3)
  let code (P : SimsCurrentSites L s) : T :=
    (simsOrderedSelectionEquiv _ _ P.core, P.a, P.b, P.fullThirdSelection)
  have hcode : Function.Injective code := by
    intro P Q h
    have hc : P.core = Q.core := (simsOrderedSelectionEquiv _ _).injective
      (congrArg Prod.fst h)
    have ha : P.a = Q.a := congrArg (fun x : T => x.2.1) h
    have hb : P.b = Q.b := congrArg (fun x : T => x.2.2.1) h
    have hs : P.fullThirdSelection = Q.fullThirdSelection :=
      congrArg (fun x : T => x.2.2.2) h
    cases P with
    | mk core a b lt distinct sel =>
      cases Q with
      | mk core' a' b' lt' distinct' sel' =>
        dsimp only at hc ha hb
        subst core'
        subst a'
        subst b'
        have hsel : sel = sel' := by
          apply Subtype.ext
          exact Finset.map_injective ((simsSelectedThirdPositions b).orderEmbOfFin rfl).toEmbedding
            (congrArg Subtype.val hs)
        subst sel'
        rfl
  refine ⟨Finite.of_injective code hcode, ?_⟩
  calc
    _ ≤ Nat.card T := Nat.card_le_card_of_injective code hcode
    _ = _ := by
      simp only [T, Nat.card_prod, Nat.card_fun, card_simsOrderedSelection, Nat.card_fin]

instance : Finite (SimsCurrentSites L s) := finite_card_simsCurrentSites.1

/-- For fixed layout and first core size, the two selected subsets contribute
binomial factors and the second pairs contribute two function factors. -/
theorem card_simsCurrentSites_le :
    Nat.card (SimsCurrentSites L s) ≤
      (L.layerSize 1).choose s * (s ^ L.layerSize 2 * (s ^ L.layerSize 2 *
        (L.layerSize 2 * s).choose (L.layerSize 3))) :=
  finite_card_simsCurrentSites.2

/-- A uniform monomial bound in any upper bound for the total number of marks. -/
theorem card_simsCurrentSites_le_pow {m : ℕ} (hm : n ≤ m) :
    Nat.card (SimsCurrentSites L s) ≤ m ^ (s + 2 * L.layerSize 2 + 2 * L.layerSize 3) := by
  classical
  cases isEmpty_or_nonempty (SimsCurrentSites L s) with
  | inl h =>
    rw [@Nat.card_of_isEmpty _ h]
    exact Nat.zero_le _
  | inr h =>
    obtain ⟨P⟩ := h
    have hL (j : ℕ) : L.layerSize j ≤ m := by
      have hloc := Fintype.card_le_of_injective (L.locate j) (L.locate j).injective
      simp only [Fintype.card_fin] at hloc
      exact hloc.trans hm
    have hs : s ≤ m := by
      have hcore := Fintype.card_le_of_injective P.core P.core.injective
      simp only [Fintype.card_fin] at hcore
      exact hcore.trans (hL 1)
    calc
      _ ≤ (L.layerSize 1).choose s * (s ^ L.layerSize 2 * (s ^ L.layerSize 2 *
          (L.layerSize 2 * s).choose (L.layerSize 3))) := card_simsCurrentSites_le
      _ ≤ m ^ s * (m ^ L.layerSize 2 * (m ^ L.layerSize 2 * (m * m) ^ L.layerSize 3)) :=
        Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hL 1) _))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.mul_le_mul (Nat.pow_le_pow_left hs _)
            ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul (hL 2) hs) _))))
      _ = _ := by
        simp only [mul_pow, ← pow_add]
        congr 1
        omega

end Erdos1160.Higman
