module

public import Erdos1160.HigmanSimsActualWeightChart
public import Erdos1160.HigmanSimsStoredRowRestriction

/-!
# Matched commutators from actual charts and earlier stored coefficients
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- The recorded fields that agree through a cut of an actual chart. -/
structure SimsStoredChartPrefix {n k : ℕ} {layout : SimsWeightChartLayout n k} {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord) (cut ξ : ℕ) : Prop where
  layer_blocks : ∀ j, k ≤ j → j < cut →
    List.ofFn (X.actual.radixExponent j) = List.ofFn (Y.actual.radixExponent j)
  power : X.power = Y.power
  bracket : ∀ a b, a < b → ∀ c, layout.weight a + layout.weight b ≤ layout.weight c →
    layout.weight c - (layout.weight a + layout.weight b) < ξ → X.bracket a b c = Y.bracket a b c

/-- A higher chart keeps common actual labels from the ambient marking. -/
structure SimsActualChartTail {n m k j : ℕ} {main : SimsWeightChartLayout n k}
    {tail : SimsWeightChartLayout m j} (X₀ : SimsActualWeightChart G main) (Y₀ : SimsActualWeightChart H main)
    (X : SimsActualWeightChart G tail) (Y : SimsActualWeightChart H tail) where
  label : Fin m ↪ Fin n
  first : ∀ a, (X.mark a : G) = (X₀.mark (label a) : G)
  second : ∀ a, (Y.mark a : H) = (Y₀.mark (label a) : H)
  weight : ∀ a, tail.weight a = main.weight (label a)
  covers : ∀ a, j ≤ main.weight a → a ∈ Set.range label

/-- Global coefficient rows are read on the actual ambient elements. -/
def simsActualChartDirectedRows {n k ξ : ℕ} {layout : SimsWeightChartLayout n k} {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (hprefix : ∀ a b, a < b → ∀ c, layout.weight a + layout.weight b ≤ layout.weight c →
      layout.weight c - (layout.weight a + layout.weight b) < ξ → X.bracket a b c = Y.bracket a b c) :
    ∀ a b, SimsStoredBracketRowInEitherOrder (fun a => (X.actual.mark a : G))
      (fun a => (Y.actual.mark a : H)) layout.weight ord (layout.weight a + layout.weight b) ξ
      ((X.actual.mark a : G), (Y.actual.mark a : H)) ((X.actual.mark b : G), (Y.actual.mark b : H)) := by
  apply simsStoredBracketRows_of_triangular
  intro a b hab
  refine ⟨X.bracket a b, Y.bracket a b, ?_, ?_, ?_, hprefix a b hab⟩
  · have h := congrArg (simsWeightSubgroup G k).subtype (X.bracket_realized a b hab)
    simpa only [inverseFirstCommutator, map_commutatorElement, map_inv, map_evalPowerWord,
      Function.comp_def, Subgroup.subtype_apply] using h
  · have h := congrArg (simsWeightSubgroup H k).subtype (Y.bracket_realized a b hab)
    simpa only [inverseFirstCommutator, map_commutatorElement, map_inv, map_evalPowerWord,
      Function.comp_def, Subgroup.subtype_apply] using h
  · intro c hc
    exact ⟨X.bracket_weight a b c hc, Y.bracket_weight a b c hc⟩

/-- The actual stored charts and matching recorded prefixes give the three
marked quotients and the commutator inclusion. The global rows supply the
normalization and bracket data without projected word hypotheses. -/
theorem exists_simsActualChart_matchedPairCommutator [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    {n n₀ n₁ n₂ k i j ξ : ℕ} {main : SimsWeightChartLayout n k}
    {li : SimsWeightChartLayout n₀ i} {lj : SimsWeightChartLayout n₁ j}
    {lij : SimsWeightChartLayout n₂ (i + j)}
    {ord : List (Fin n)} {oi : List (Fin n₀)} {oj : List (Fin n₁)} {oij : List (Fin n₂)}
    (X₀ : SimsStoredWeightChart G main ord) (Y₀ : SimsStoredWeightChart H main ord)
    (Xᵢ : SimsStoredWeightChart G li oi) (Yᵢ : SimsStoredWeightChart H li oi)
    (Xⱼ : SimsStoredWeightChart G lj oj) (Yⱼ : SimsStoredWeightChart H lj oj)
    (X : SimsStoredWeightChart G lij oij) (Y : SimsStoredWeightChart H lij oij)
    (ti : SimsActualChartTail X₀.actual Y₀.actual Xᵢ.actual Yᵢ.actual)
    (tj : SimsActualChartTail X₀.actual Y₀.actual Xⱼ.actual Yⱼ.actual)
    (tij : SimsActualChartTail X₀.actual Y₀.actual X.actual Y.actual)
    (pi : SimsStoredChartPrefix Xᵢ Yᵢ (i + ξ) ξ)
    (pj : SimsStoredChartPrefix Xⱼ Yⱼ (j + ξ) ξ)
    (pij : SimsStoredChartPrefix X Y (i + j + ξ) ξ)
    (hp : ∀ a b, a < b → ∀ c, main.weight a + main.weight b ≤ main.weight c →
      main.weight c - (main.weight a + main.weight b) < ξ → X₀.bracket a b c = Y₀.bracket a b c) :
    ∃ (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
      (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
      (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ)),
      (∀ a, eᵢ (simsWeightStripMap G i (i + ξ) (Xᵢ.actual.mark a)) =
        simsWeightStripMap H i (i + ξ) (Yᵢ.actual.mark a)) ∧
      (∀ a, eⱼ (simsWeightStripMap G j (j + ξ) (Xⱼ.actual.mark a)) =
        simsWeightStripMap H j (j + ξ) (Yⱼ.actual.mark a)) ∧
      (∀ a, e (simsWeightStripMap G (i + j) (i + j + ξ) (X.actual.mark a)) =
        simsWeightStripMap H (i + j) (i + j + ξ) (Y.actual.mark a)) ∧
      ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  obtain ⟨eᵢ, heᵢ⟩ := exists_simsWeightStripEquiv_of_actualCharts Xᵢ Yᵢ
    (Nat.le_add_right _ _) (Nat.le_succ _) pi.layer_blocks pi.power pi.bracket
  obtain ⟨eⱼ, heⱼ⟩ := exists_simsWeightStripEquiv_of_actualCharts Xⱼ Yⱼ
    (Nat.le_add_right _ _) (Nat.le_succ _) pj.layer_blocks pj.power pj.bracket
  obtain ⟨e, he⟩ := exists_simsWeightStripEquiv_of_actualCharts X Y
    (Nat.le_add_right _ _) (Nat.le_succ _) pij.layer_blocks pij.power pij.bracket
  refine ⟨eᵢ, eⱼ, e, heᵢ, heⱼ, he, ?_⟩
  exact simsWeightMatchedPairs_commutator_le_of_chartRows li.positive lj.positive eᵢ eⱼ e
    Xᵢ.actual.mark Yᵢ.actual.mark Xⱼ.actual.mark Yⱼ.actual.mark X.actual.mark Y.actual.mark
    Xᵢ.actual.generates Xⱼ.actual.generates X.actual.generates heᵢ heⱼ he
    ti.label tj.label tij.label (fun a => (X₀.actual.mark a : G)) (fun a => (Y₀.actual.mark a : H))
    main.weight ord ti.first ti.second tj.first tj.second tij.first tij.second
    (fun a => (li.min_weight a).trans_eq (ti.weight a))
    (fun a => (lj.min_weight a).trans_eq (tj.weight a))
    (fun a => (lij.min_weight a).trans_eq (tij.weight a))
    X₀.actual.mark_weight Y₀.actual.mark_weight tij.covers (simsActualChartDirectedRows X₀ Y₀ hp)

end Erdos1160.Higman
