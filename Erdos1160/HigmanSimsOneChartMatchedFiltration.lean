module

public import Erdos1160.HigmanSimsOneChartMatchedPair

import all Erdos1160.HigmanSimsStoredChartWeightAttachment

/-!
# A compatible family of matched strips for one recorded prefix
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {n : ℕ} {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}

/-- A comparison on an actual chart is determined by its images on the marks. -/
theorem SimsActualWeightChart.stripComparison_unique [Group.IsNilpotent G]
    {m j c : ℕ} {L : SimsWeightChartLayout m j}
    (X : SimsActualWeightChart G L) (Y : SimsActualWeightChart H L)
    (e E : simsWeightStrip G j c ≃* simsWeightStrip H j c)
    (he : ∀ a, e (simsWeightStripMap G j c (X.mark a)) = simsWeightStripMap H j c (Y.mark a))
    (hE : ∀ a, E (simsWeightStripMap G j c (X.mark a)) = simsWeightStripMap H j c (Y.mark a)) :
    e = E := by
  apply MulEquiv.toMonoidHom_injective
  apply MonoidHom.eq_of_eqOn_dense (simsWeightStripMap_marks_generate X.mark X.generates)
  rintro _ ⟨a, rfl⟩
  exact (he a).trans (hE a).symm

/-- Paired actual charts with common layer radices and coefficients of lower
excess yield one descending filtration closed under the weighted bracket. -/
theorem exists_simsOneChart_matchedFiltration
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {ξ : ℕ} (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (P : ∀ c, SimsStoredChartPrefix X Y c ξ) :
    let T := SimsWeightChartTailLayout.ofCut layout
    ∃ e : ∀ i, 1 ≤ i → simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ),
      (∀ i hi a, e i hi (simsWeightStripMap G i (i + ξ) ((T i).restrictMark hi X.actual a)) =
        simsWeightStripMap H i (i + ξ) ((T i).restrictMark hi Y.actual a)) ∧
      let F := fun i => if hi : 1 ≤ i then simsWeightMatchedPairs (e i hi) else ⊤
      Antitone F ∧ ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j) := by
  let T := SimsWeightChartTailLayout.ofCut layout
  have exists_e (i : ℕ) (hi : 1 ≤ i) :=
    (P (i + ξ)).exists_tailComparison (T i) hi (Nat.le_add_right i ξ) le_rfl (Nat.le_succ (i + ξ))
  let e (i : ℕ) (hi : 1 ≤ i) := Classical.choose (exists_e i hi)
  have he (i : ℕ) (hi : 1 ≤ i) (a : Fin (T i).length) :
      e i hi (simsWeightStripMap G i (i + ξ) ((T i).restrictMark hi X.actual a)) =
        simsWeightStripMap H i (i + ξ) ((T i).restrictMark hi Y.actual a) :=
    Classical.choose_spec (exists_e i hi) a
  let F := fun i => if hi : 1 ≤ i then simsWeightMatchedPairs (e i hi) else ⊤
  refine ⟨e, he, show Antitone F ∧ _ from ⟨?_, ?_⟩⟩
  · intro i j hij
    by_cases hi : 1 ≤ i
    · have hj : 1 ≤ j := hi.trans hij
      simp only [F, dite_eq_left hi, dite_eq_left hj]
      have h := (T i).comparison_commutes (T j) hi hij (Nat.add_le_add_right hij ξ)
        X.actual Y.actual (e i hi) (e j hj) (he i hi) (he j hj)
      exact simsWeightMatchedPairs_le_of_projected_marks hij (e i hi) (e j hj)
        (simsWeightStripMap G j (j + ξ) ∘ (T j).restrictMark hj X.actual)
        (simsWeightStripMap_marks_generate _ ((T j).restrictActual hj X.actual).generates)
        (fun a => DFunLike.congr_fun h _)
    · simp only [F, dite_eq_right hi]
      exact le_top
  · intro i j hi hj
    have hij : 1 ≤ i + j := hi.trans_le (Nat.le_add_right i j)
    obtain ⟨u, v, w, hu, hv, hw, hbracket⟩ :=
      exists_simsOneChart_matchedPairCommutator X Y hi hj (P (i + j + ξ))
    have hu' := ((T i).restrictActual hi X.actual).stripComparison_unique
      ((T i).restrictActual hi Y.actual) u (e i hi) hu (he i hi)
    have hv' := ((T j).restrictActual hj X.actual).stripComparison_unique
      ((T j).restrictActual hj Y.actual) v (e j hj) hv (he j hj)
    have hw' := ((T (i + j)).restrictActual hij X.actual).stripComparison_unique
      ((T (i + j)).restrictActual hij Y.actual) w (e (i + j) hij) hw (he (i + j) hij)
    simpa only [F, dite_eq_left (c := 1 ≤ i) hi, dite_eq_left (c := 1 ≤ j) hj,
      dite_eq_left hij, hu', hv', hw'] using hbracket

end Erdos1160.Higman
