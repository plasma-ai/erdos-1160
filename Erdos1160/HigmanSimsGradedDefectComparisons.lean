module

public import Erdos1160.HigmanSimsOneChartMatchedFiltration
public import Erdos1160.HigmanSimsOneExcessChartAdapter
public import Erdos1160.HigmanSimsGradedDefectSplitting

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {n ξ : ℕ} {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

/-- Truncating the graph of the high comparison gives a subgroup of
the graph of the low comparison. -/
theorem simsMatched_le_of_diagram {i j c d : ℕ} (hij : i ≤ j) (hcd : c ≤ d)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (E : simsWeightStrip G j d ≃* simsWeightStrip H j d)
    (h : e.toMonoidHom.comp (simsWeightStripTruncate G hij hcd) =
      (simsWeightStripTruncate H hij hcd).comp E.toMonoidHom) :
    simsWeightMatchedAtCut E ≤ simsWeightMatchedAtCut e := by
  intro z hz
  obtain ⟨⟨hz₀, hz₁⟩, a, ha₀, ha₁⟩ := mem_simsMatchedPairs.mp hz
  let f := simsWeightStripTruncate G hij hcd
  let g := simsWeightStripTruncate H hij hcd
  refine mem_simsMatchedPairs.mpr
    ⟨⟨simsWeightSubgroup_antitone hij hz₀, simsWeightSubgroup_antitone hij hz₁⟩, f a, ?_, ?_⟩
  · change simsWeightCutMap G hcd (a : G ⧸ simsWeightSubgroup G d) = _
    rw [ha₀, simsWeightCutMap_projection]
  · change (e (f a) : H ⧸ simsWeightSubgroup H c) = _
    have he : e (f a) = g (E a) := DFunLike.congr_fun h a
    rw [he]
    change simsWeightCutMap H hcd (E a : H ⧸ simsWeightSubgroup H d) = _
    rw [ha₁, simsWeightCutMap_projection]

/-- One chart prefix in every relevant cut produces both comparisons,
their marking, and both diagrams in every positive degree. -/
theorem exists_simsUniformDefectComparisons [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] (P : ∀ c, SimsStoredChartPrefix X Y c ξ) :
    ∃ (e : ∀ i, 0 < i → simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
      (E : ∀ i, 0 < i → simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1)),
      (∀ i hi, SimsOneExcessPreserves hi (e i hi) X Y) ∧
      (∀ i hi, SimsOneExcessPreserves hi (E i hi) X Y) ∧
      (∀ i hi, (e i hi).toMonoidHom.comp (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
        (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp (E i hi).toMonoidHom) ∧
      (∀ i hi, (E i hi).toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i)
          (show i + ξ + 1 ≤ i + 1 + ξ from by omega)) =
        (simsWeightStripTruncate H (Nat.le_succ i) (show i + ξ + 1 ≤ i + 1 + ξ from by omega)).comp
          (e (i + 1) (Nat.succ_pos i)).toMonoidHom) ∧
      let F := fun i => if hi : 0 < i then simsWeightMatchedPairs (e i hi) else ⊤
      Antitone F ∧ ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j) := by
  obtain ⟨e, he, hF, hb⟩ := exists_simsOneChart_matchedFiltration X Y P
  let T := SimsWeightChartTailLayout.ofCut layout
  have hE (i : ℕ) (hi : 0 < i) := (P (i + ξ + 1)).exists_tailComparison (T i) hi
    (show i ≤ i + ξ + 1 from by omega) (le_rfl : i + ξ + 1 ≤ i + ξ + 1) le_rfl
  choose E mE using hE
  exact ⟨e, E, he, mE, fun i hi => (T i).comparison_commutes (T i) hi le_rfl
    (Nat.le_succ (i + ξ)) X.actual Y.actual (e i hi) (E i hi) (he i hi) (mE i hi),
    fun i hi => (T i).comparison_commutes (T (i + 1)) hi (Nat.le_succ i) (by omega)
      X.actual Y.actual (E i hi) (e (i + 1) (Nat.succ_pos i)) (mE i hi) (he _ _),
    hF, hb⟩

end Erdos1160.Higman
