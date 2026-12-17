module

public import Erdos1160.HigmanSimsOneChartMatchedPair

meta import Lean.Elab.Tactic.Omega

/-!
# Compatible next-cut comparisons from one marking
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {G H : Type*} [Group G] [Group H]
variable {n k i ξ : ℕ} {layout : SimsWeightChartLayout n k} {ord : List (Fin n)}

/-- The low cutoff, the one-step extension, and the next degree admit
compatible comparisons preserving their actual shared chart marks. -/
theorem SimsStoredChartPrefix.exists_nextCutComparisons
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}
    (P : SimsStoredChartPrefix X Y (i + ξ + 1) ξ) (hi : k ≤ i) :
    let U := SimsWeightChartTailLayout.ofCut layout i
    let V := SimsWeightChartTailLayout.ofCut layout (i + 1)
    let hs : i + ξ + 1 ≤ i + 1 + ξ := by omega
    ∃ (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
      (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
      (eNext : simsWeightStrip G (i + 1) (i + 1 + ξ) ≃* simsWeightStrip H (i + 1) (i + 1 + ξ)),
      (∀ a, e (simsWeightStripMap G i (i + ξ) (U.restrictMark hi X.actual a)) =
        simsWeightStripMap H i (i + ξ) (U.restrictMark hi Y.actual a)) ∧
      (∀ a, E (simsWeightStripMap G i (i + ξ + 1) (U.restrictMark hi X.actual a)) =
        simsWeightStripMap H i (i + ξ + 1) (U.restrictMark hi Y.actual a)) ∧
      (∀ a, eNext (simsWeightStripMap G (i + 1) (i + 1 + ξ)
        (V.restrictMark (hi.trans (Nat.le_succ i)) X.actual a)) =
          simsWeightStripMap H (i + 1) (i + 1 + ξ)
            (V.restrictMark (hi.trans (Nat.le_succ i)) Y.actual a)) ∧
      e.toMonoidHom.comp (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
        (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp E.toMonoidHom ∧
      E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) hs) =
        (simsWeightStripTruncate H (Nat.le_succ i) hs).comp eNext.toMonoidHom := by
  let U := SimsWeightChartTailLayout.ofCut layout i
  let V := SimsWeightChartTailLayout.ofCut layout (i + 1)
  have hlow : i ≤ i + ξ := Nat.le_add_right i ξ
  have hstep : i + ξ ≤ i + ξ + 1 := Nat.le_succ _
  have hcut : i + 1 + ξ ≤ i + ξ + 1 := by omega
  have hs : i + ξ + 1 ≤ i + 1 + ξ := by omega
  obtain ⟨e, he⟩ := P.exists_tailComparison U hi hlow hstep hstep
  obtain ⟨E, hE⟩ := P.exists_tailComparison U hi (hlow.trans hstep) le_rfl le_rfl
  obtain ⟨eNext, heNext⟩ := P.exists_tailComparison V (hi.trans (Nat.le_succ i))
    (Nat.le_add_right (i + 1) ξ) hcut (Nat.le_succ (i + 1 + ξ))
  exact ⟨e, E, eNext, he, hE, heNext,
    U.comparison_commutes U hi le_rfl hstep X.actual Y.actual e E he hE,
    U.comparison_commutes V hi (Nat.le_succ i) hs X.actual Y.actual E eNext hE heNext⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsStoredChartPrefix.exists_nextCutComparisons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsStoredChartPrefix.exists_nextCutComparisons
