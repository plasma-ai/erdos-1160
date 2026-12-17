module

public import Erdos1160.HigmanSimsSelectedSecondPivotBudget
public import Erdos1160.HigmanSimsCurrentLayerSizes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {n s : ℕ} {L : SimsWeightChartLayout n 1}

/-- Common first-layer core, distinct second defining positions, and selected third positions. -/
structure SimsCurrentSites (L : SimsWeightChartLayout n 1) (s : ℕ) where
  core : Fin s ↪o Fin (L.layerSize 1)
  a : Fin (L.layerSize 2) → Fin s
  b : Fin (L.layerSize 2) → Fin s
  lt : ∀ j, a j < b j
  distinct : Function.Injective (fun j => (core (a j), core (b j)))
  sel : SimsOrderedSelection (simsSelectedThirdPositions b).card (L.layerSize 3)

namespace SimsCurrentSites

variable (P : SimsCurrentSites L s)

abbrev mark : Fin s ↪o Fin n := P.core.trans (L.locate 1)

theorem weight_mark (k : Fin s) : L.weight (P.mark k) = 1 := L.locate_weight 1 _

def secondSite : Fin (L.layerSize 2) ↪ SimsFirstPairWithCoreEndpoint P.core where
  toFun j := ⟨⟨(P.core (P.a j), P.core (P.b j)), P.core.strictMono (P.lt j)⟩, Or.inl ⟨P.a j, rfl⟩⟩
  inj' _ _ h := P.distinct (congrArg (fun p : SimsFirstPairWithCoreEndpoint P.core => p.val.val) h)

abbrev First := ((Set.range P.secondSite)ᶜ : Set (SimsFirstPairWithCoreEndpoint P.core))

abbrev Outside := SimsFirstPairOutsideCore P.core

abbrev Mixed := ((Set.range (simsOrderedSelectionLabel P.sel).toEmbedding)ᶜ : Set (Fin (simsSelectedThirdPositions P.b).card))

abbrev Higher (L : SimsWeightChartLayout n 1) := {p : Fin n // 3 ≤ L.weight p}

def thirdSite (z : Fin (L.layerSize 3)) := simsSelectedThirdLabel P.b (simsOrderedSelectionLabel P.sel z)

def mixedSite (i : P.Mixed) := simsSelectedThirdLabel P.b i.val

theorem heavy_lt_mark (p : Fin n) (hp : 1 < L.weight p) (k : Fin s) : p < P.mark k := by
  apply lt_of_not_ge
  intro h
  have hw := L.antitone_weight h
  rw [P.weight_mark] at hw
  omega

theorem card_first : Nat.card P.First = (L.layerSize 1).choose 2 - (L.layerSize 1 - s).choose 2 - L.layerSize 2 :=
  card_simsFirstPairWithCoreEndpoint_without_pivots P.core P.secondSite

theorem card_mixed : Nat.card P.Mixed = (simsSelectedThirdPositions P.b).card - L.layerSize 3 := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ((Set.range (simsOrderedSelectionLabel P.sel).toEmbedding)ᶜ : Set _) = _
  rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]

end SimsCurrentSites

variable {R : Type*} [Group R]

/-- The output digits for one ordered row, in the fixed reference radices. -/
abbrev SimsCurrentDigits (Z : SimsActualWeightChart R L) (u : ℕ) :=
  (t : Fin (L.layerSize u)) → Fin (Z.rawRadix (L.locate u t))

theorem card_simsCurrentDigits [Group.IsNilpotent R] (Z : SimsActualWeightChart R L) {u : ℕ} (hu : 0 < u) :
    Nat.card (SimsCurrentDigits Z u) = 2 ^ ∑ t, Z.radixExponent u t := by
  classical
  change Nat.card ((t : Fin (L.layerSize u)) → Fin (Z.rawRadix (L.locate u t))) = _
  rw [Nat.card_pi]
  simp only [Nat.card_fin, Z.rawRadix_locate u hu]
  exact Finset.prod_pow_eq_pow_sum _ _ _

abbrev SimsCurrentInside (P : SimsCurrentSites L s) (Z : SimsActualWeightChart R L) (ξ : ℕ) :=
  (P.First → SimsCurrentDigits Z (2 + ξ)) × (P.Mixed → SimsCurrentDigits Z (3 + ξ)) ×
    ((p : SimsCurrentSites.Higher L) → Fin s → SimsCurrentDigits Z (L.weight p.val + 1 + ξ))

theorem card_simsCurrentInside [Group.IsNilpotent R] (P : SimsCurrentSites L s) (Z : SimsActualWeightChart R L) (ξ : ℕ) :
    let A := fun u => 2 ^ ∑ t, Z.radixExponent u t
    Nat.card (SimsCurrentInside P Z ξ) =
      A (2 + ξ) ^ ((L.layerSize 1).choose 2 - (L.layerSize 1 - s).choose 2 - L.layerSize 2) *
      (A (3 + ξ) ^ ((simsSelectedThirdPositions P.b).card - L.layerSize 3) *
      ∏ p : SimsCurrentSites.Higher L, A (L.weight p.val + 1 + ξ) ^ s) := by
  classical
  dsimp only
  unfold SimsCurrentInside
  have hhigher : (∏ p : SimsCurrentSites.Higher L, Nat.card (Fin s → SimsCurrentDigits Z (L.weight p.val + 1 + ξ))) =
      ∏ p : SimsCurrentSites.Higher L, (2 ^ ∑ t, Z.radixExponent (L.weight p.val + 1 + ξ) t) ^ s := by
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.card_fun, Nat.card_fin, card_simsCurrentDigits Z (by omega : 0 < L.weight p.val + 1 + ξ)]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_pi (β := fun p : SimsCurrentSites.Higher L => Fin s → SimsCurrentDigits Z (L.weight p.val + 1 + ξ)), P.card_first, P.card_mixed,
    card_simsCurrentDigits Z (by omega : 0 < 2 + ξ), card_simsCurrentDigits Z (by omega : 0 < 3 + ξ), hhigher]

end Erdos1160.Higman
