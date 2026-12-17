module

public import Erdos1160.HigmanSimsTailChartRestriction
public import Erdos1160.HigmanSimsNestedStoredOrder

/-!
# Matched commutators from coherent tails of a single marking
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {n k i j : ℕ} {layout : SimsWeightChartLayout n k} {ord : List (Fin n)}

/-- Nested weight cuts induce the same order as the direct restriction. -/
theorem SimsWeightChartTailLayout.restrictStoredOrder_inclusion
    (U : SimsWeightChartTailLayout layout i) (V : SimsWeightChartTailLayout layout j) (hij : i ≤ j)
    (ord : List (Fin n)) :
    simsRestrictStoredOrder (V.inclusion U hij).toEmbedding
      (simsRestrictStoredOrder U.label.toEmbedding ord) = simsRestrictStoredOrder V.label.toEmbedding ord := by
  calc
    _ = simsRestrictStoredOrder ((V.inclusion U hij).toEmbedding.trans U.label.toEmbedding) ord :=
      simsRestrictStoredOrder_trans (V.inclusion U hij).toEmbedding U.label.toEmbedding ord
    _ = _ := congrArg (fun f => simsRestrictStoredOrder f ord)
      (Function.Embedding.ext (V.label_inclusion_eq U hij))

/-- Both strip comparisons commute with truncation because the shared labels
are representatives of the same actual group elements. -/
theorem SimsWeightChartTailLayout.comparison_commutes
    [Group.IsNilpotent G] [Group.IsNilpotent H] {c d : ℕ}
    (U : SimsWeightChartTailLayout layout i) (V : SimsWeightChartTailLayout layout j)
    (hi : k ≤ i) (hij : i ≤ j) (hcd : c ≤ d)
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (E : simsWeightStrip G j d ≃* simsWeightStrip H j d)
    (he : ∀ a, e (simsWeightStripMap G i c (U.restrictMark hi X a)) =
      simsWeightStripMap H i c (U.restrictMark hi Y a))
    (hE : ∀ a, E (simsWeightStripMap G j d (V.restrictMark (hi.trans hij) X a)) =
      simsWeightStripMap H j d (V.restrictMark (hi.trans hij) Y a)) :
    e.toMonoidHom.comp (simsWeightStripTruncate G hij hcd) =
      (simsWeightStripTruncate H hij hcd).comp E.toMonoidHom := by
  apply simsWeightStripEquiv_commutes_truncate_of_marks hij hcd e E
    (V.restrictMark (hi.trans hij) X) (V.restrictMark (hi.trans hij) Y)
    (U.restrictMark hi X) (U.restrictMark hi Y) (V.inclusion U hij)
    (V.restrictActual (hi.trans hij) X).generates _ _ he hE
  · intro a
    exact congrArg (fun b => (X.mark b : G)) (V.label_inclusion_eq U hij a).symm
  · intro a
    exact congrArg (fun b => (Y.mark b : H)) (V.label_inclusion_eq U hij a).symm

/-- One common stored prefix gives marked quotient comparisons through any
eligible cutoff in a retained tail. -/
theorem SimsStoredChartPrefix.exists_tailComparison
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord} {cut c ξ : ℕ}
    (P : SimsStoredChartPrefix X Y cut ξ) (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (hjc : j ≤ c) (hc : c ≤ cut) (hdepth : c ≤ j + ξ + 1) :
    ∃ e : simsWeightStrip G j c ≃* simsWeightStrip H j c, ∀ a,
      e (simsWeightStripMap G j c (T.restrictMark hj X.actual a)) =
        simsWeightStripMap H j c (T.restrictMark hj Y.actual a) := by
  have p := P.restrict T hj hc
  exact exists_simsWeightStripEquiv_of_actualCharts (T.restrictStored hj X) (T.restrictStored hj Y)
    hjc hdepth p.layer_blocks p.power p.bracket

/-- The common stored prefix of two ambient charts supplies all three actual
tail charts and the degreewise matched-pair commutator inclusion. -/
theorem exists_simsOneChart_matchedPairCommutator
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {ξ : ℕ} (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (hi : k ≤ i) (hj : k ≤ j) (P : SimsStoredChartPrefix X Y (i + j + ξ) ξ) :
    let U := SimsWeightChartTailLayout.ofCut layout i
    let V := SimsWeightChartTailLayout.ofCut layout j
    let W := SimsWeightChartTailLayout.ofCut layout (i + j)
    let hij : k ≤ i + j := hi.trans (Nat.le_add_right i j)
    ∃ (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
      (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
      (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ)),
      (∀ a, eᵢ (simsWeightStripMap G i (i + ξ) (U.restrictMark hi X.actual a)) =
        simsWeightStripMap H i (i + ξ) (U.restrictMark hi Y.actual a)) ∧
      (∀ a, eⱼ (simsWeightStripMap G j (j + ξ) (V.restrictMark hj X.actual a)) =
        simsWeightStripMap H j (j + ξ) (V.restrictMark hj Y.actual a)) ∧
      (∀ a, e (simsWeightStripMap G (i + j) (i + j + ξ) (W.restrictMark hij X.actual a)) =
        simsWeightStripMap H (i + j) (i + j + ξ) (W.restrictMark hij Y.actual a)) ∧
      ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  let U := SimsWeightChartTailLayout.ofCut layout i
  let V := SimsWeightChartTailLayout.ofCut layout j
  let W := SimsWeightChartTailLayout.ofCut layout (i + j)
  have hij : k ≤ i + j := hi.trans (Nat.le_add_right i j)
  exact exists_simsActualChart_matchedPairCommutator X Y
    (U.restrictStored hi X) (U.restrictStored hi Y)
    (V.restrictStored hj X) (V.restrictStored hj Y)
    (W.restrictStored hij X) (W.restrictStored hij Y)
    (U.actualTail hi X.actual Y.actual) (V.actualTail hj X.actual Y.actual)
    (W.actualTail hij X.actual Y.actual)
    (P.restrict U hi (Nat.add_le_add_right (Nat.le_add_right i j) ξ))
    (P.restrict V hj (Nat.add_le_add_right (Nat.le_add_left j i) ξ))
    (P.restrict W hij le_rfl) P.bracket

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsOneChart_matchedPairCommutator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsOneChart_matchedPairCommutator
