module

public import Erdos1160.HigmanSimsMatchedPairNextCut
public import Erdos1160.HigmanSimsNextCutChartNormalForms

/-!
# The next-cut difference in the digits of an actual chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H : Type*} [Group G] [Group H] [Finite H] [Group.IsNilpotent H]

/-- The matched pair's central difference is obtained by decoding the two
kernel digit tuples in the ordered cutoff layer of the target chart. -/
theorem SimsActualWeightChart.exists_nextCut_digitEvaluator
    {n i ξ : ℕ} {layout : SimsWeightChartLayout n i}
    (Y : SimsActualWeightChart H layout)
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
    (h : e.toMonoidHom.comp
        (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
      (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp E.toMonoidHom) :
    let c := i + ξ
    let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ c)
    let f₀ := E.toMonoidHom.comp (simsMatchedPairStripFst e (c + 1))
    let f₁ := simsMatchedPairStripSnd e (c + 1)
    let a := simsWeightStripMap H i (c + 1) ∘ Y.mark
    let b := simsWeightStripNextKernelEquiv H (Nat.le_add_right i ξ) ∘
      simsWeightChartProjectedMarks layout Y.mark Y.mark_weight c
    let r := Y.cutRadix c
    let t := fun p : Fin (layout.layerSize c) => 2 ^ Y.radixExponent c p
    ∃ coeff : simsWeightStrip H i (c + 1) → ((p : Fin (layout.layerSize c)) → Fin (t p)),
      Function.Injective (fun z => (q z, coeff z)) ∧
      (∀ d u, coeff (relativePrefixWord a r le_rfl d *
        relativePrefixWord (fun p => (b p : simsWeightStrip H i (c + 1))) t le_rfl u) = u) ∧
      ∀ v, f₁ v / f₀ v =
        relativePrefixWord (fun p => (b p : simsWeightStrip H i (c + 1))) t le_rfl (coeff (f₁ v)) /
        relativePrefixWord (fun p => (b p : simsWeightStrip H i (c + 1))) t le_rfl (coeff (f₀ v)) := by
  dsimp only
  let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))
  let f₀ := E.toMonoidHom.comp (simsMatchedPairStripFst e (i + ξ + 1))
  let f₁ := simsMatchedPairStripSnd e (i + ξ + 1)
  let a := simsWeightStripMap H i (i + ξ + 1) ∘ Y.mark
  let b := simsWeightStripNextKernelEquiv H (Nat.le_add_right i ξ) ∘
    simsWeightChartProjectedMarks layout Y.mark Y.mark_weight (i + ξ)
  have hquot (v : simsWeightMatchedPairs e) : q (f₁ v) = q (f₀ v) :=
    simsMatchedPairNextCut_agrees_after_truncate e E h v
  have hcenter := simsWeightStripTruncate_next_ker_le_center H (i := i)
    (layout.positive.trans_le (Nat.le_add_right i ξ))
  obtain ⟨D, hD⟩ := Y.exists_cut_normalForm (Nat.le_add_right i ξ)
  obtain ⟨K, hK⟩ := Y.exists_nextKernel_normalForm (Nat.le_add_right i ξ)
  obtain ⟨coeff, hinj, hread, hdiff⟩ := exists_simsCentralStripDifference_digitEvaluator_of_surjective
    q (simsWeightStripTruncate_self_surjective H (Nat.le_succ (i + ξ))) hcenter f₀ f₁ hquot
    a b (Y.cutRadix (i + ξ)) (fun p => 2 ^ Y.radixExponent (i + ξ) p) D hD K hK
  refine ⟨coeff, hinj, hread, fun v => ?_⟩
  have hv := congrArg (fun z : q.ker => (z : simsWeightStrip H i (i + ξ + 1))) (hdiff v)
  change f₁ v / f₀ v = q.ker.subtype (K (coeff (f₁ v)) / K (coeff (f₀ v))) at hv
  rw [map_div, hK (coeff (f₁ v)), hK (coeff (f₀ v)),
    map_relativePrefixWord, map_relativePrefixWord] at hv
  exact hv

end Erdos1160.Higman
