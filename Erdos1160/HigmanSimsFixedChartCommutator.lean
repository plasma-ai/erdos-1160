module

public import Erdos1160.HigmanSimsOneChartMatchedPair

/-!
# Commutators for the chosen marked comparisons of one chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {n k i j : ℕ} {layout : SimsWeightChartLayout n k} {ord : List (Fin n)}

/-- The images of an actual tail's marks determine its strip comparison. -/
theorem SimsWeightChartTailLayout.comparison_unique
    [Group.IsNilpotent G] {c : ℕ}
    (U : SimsWeightChartTailLayout layout i) (hi : k ≤ i) (X : SimsActualWeightChart G layout)
    {e E : simsWeightStrip G i c ≃* simsWeightStrip H i c}
    (he : ∀ p, e (simsWeightStripMap G i c (U.restrictMark hi X p)) =
      E (simsWeightStripMap G i c (U.restrictMark hi X p))) :
    e = E := by
  let f := simsWeightStripMap G i c
  have h : e.toMonoidHom.comp f = E.toMonoidHom.comp f := by
    apply MonoidHom.eq_of_eqOn_dense (U.restrictActual hi X).generates
    rintro _ ⟨p, rfl⟩
    exact he p
  apply MulEquiv.ext
  intro a
  obtain ⟨z, rfl⟩ := simsWeightStripMap_surjective G i c a
  exact DFunLike.congr_fun h z

/-- The actual-chart commutator endpoint applies to the marked comparisons
already selected for the low and high cuts of the same charts. -/
theorem SimsStoredChartPrefix.matchedPairCommutator_of_marked
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord} {ξ : ℕ}
    (P : SimsStoredChartPrefix X Y (i + j + ξ) ξ) (hi : k ≤ i) (hj : k ≤ j)
    (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
    (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ))
    (heᵢ : ∀ p, eᵢ (simsWeightStripMap G i (i + ξ)
        ((SimsWeightChartTailLayout.ofCut layout i).restrictMark hi X.actual p)) =
      simsWeightStripMap H i (i + ξ)
        ((SimsWeightChartTailLayout.ofCut layout i).restrictMark hi Y.actual p))
    (heⱼ : ∀ p, eⱼ (simsWeightStripMap G j (j + ξ)
        ((SimsWeightChartTailLayout.ofCut layout j).restrictMark hj X.actual p)) =
      simsWeightStripMap H j (j + ξ)
        ((SimsWeightChartTailLayout.ofCut layout j).restrictMark hj Y.actual p))
    (he : ∀ p, e (simsWeightStripMap G (i + j) (i + j + ξ)
        ((SimsWeightChartTailLayout.ofCut layout (i + j)).restrictMark (hi.trans (Nat.le_add_right i j))
          X.actual p)) =
      simsWeightStripMap H (i + j) (i + j + ξ)
        ((SimsWeightChartTailLayout.ofCut layout (i + j)).restrictMark (hi.trans (Nat.le_add_right i j))
          Y.actual p)) :
    ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  obtain ⟨fᵢ, fⱼ, f, hfᵢ, hfⱼ, hf, hbr⟩ := exists_simsOneChart_matchedPairCommutator X Y hi hj P
  have hᵢ : eᵢ = fᵢ := (SimsWeightChartTailLayout.ofCut layout i).comparison_unique hi X.actual
    (fun p => (heᵢ p).trans (hfᵢ p).symm)
  have hⱼ : eⱼ = fⱼ := (SimsWeightChartTailLayout.ofCut layout j).comparison_unique hj X.actual
    (fun p => (heⱼ p).trans (hfⱼ p).symm)
  have hlast : e = f :=
    (SimsWeightChartTailLayout.ofCut layout (i + j)).comparison_unique (hi.trans (Nat.le_add_right i j))
      X.actual (fun p => (he p).trans (hf p).symm)
  rwa [hᵢ, hⱼ, hlast]

end Erdos1160.Higman
