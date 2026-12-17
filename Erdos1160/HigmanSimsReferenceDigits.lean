module

public import Erdos1160.HigmanSimsReferenceRowValue
public import Erdos1160.HigmanSimsRelativeRadices
public import Mathlib.Algebra.BigOperators.Fin

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] {n c : ℕ} {layout : SimsWeightChartLayout n 1}

private theorem simsSliceMark_zero (Z : SimsActualWeightChart R layout) (p : Fin n)
    (hp : layout.weight p ≠ c) : Z.sliceMark c p = 0 := by
  by_cases h : c ≤ layout.weight p
  · rw [SimsActualWeightChart.sliceMark, dite_eq_left h]
    change Additive.ofMul (simsWeightStripMap R c (c + 1) _) = 0
    apply congrArg Additive.ofMul
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone (by omega : c + 1 ≤ layout.weight p)
      (Z.mark_weight p))
  · simp only [SimsActualWeightChart.sliceMark, dite_eq_right h]

theorem SimsActualWeightChart.sliceValue_finRange (Z : SimsActualWeightChart R layout) (r : Fin n → ℕ) :
    Z.sliceValue c (List.finRange n) r =
      ∑ p : Fin (layout.layerSize c), r (layout.locate c p) •
        Z.homogeneousMark c (layout.locate c p) (layout.locate_weight c p).ge := by
  rw [SimsActualWeightChart.sliceValue, ← Fin.sum_univ_def]
  symm
  apply Fintype.sum_of_injective (layout.locate c) (layout.locate c).injective
  · intro p hp
    have hw : layout.weight p ≠ c := fun h => hp (layout.locate_of_weight h)
    rw [simsSliceMark_zero Z p hw, nsmul_zero]
  · intro p
    simp only [SimsActualWeightChart.sliceMark, dite_eq_left (layout.locate_weight c p).ge]

/-- The cyclic-relative bounds make decoding into one fixed factor injective on current digits. -/
theorem SimsActualWeightChart.sliceValue_finRange_eq_iff [Finite R] (Z : SimsActualWeightChart R layout)
    (hc : 0 < c) (r t : Fin n → ℕ)
    (hr : ∀ p, r (layout.locate c p) < 2 ^ Z.radixExponent c p)
    (ht : ∀ p, t (layout.locate c p) < 2 ^ Z.radixExponent c p) :
    Z.sliceValue c (List.finRange n) r = Z.sliceValue c (List.finRange n) t ↔
      ∀ p, r (layout.locate c p) = t (layout.locate c p) := by
  let b := simsWeightChartProjectedMarks layout Z.mark Z.mark_weight c
  obtain ⟨e, he⟩ := exists_simsAbelianLayerRelativeNormalForm b (Z.radixExponent c)
    (Z.layer_generates c hc) (Z.layer_relIndex c hc)
  have hval (f : Fin n → ℕ) (hf : ∀ p, f (layout.locate c p) < 2 ^ Z.radixExponent c p) :
      (Z.sliceValue c (List.finRange n) f).toMul = e (fun p => ⟨f (layout.locate c p), hf p⟩) := by
    rw [Z.sliceValue_finRange, he]
    simp only [toMul_sum, toMul_nsmul, relativePrefixWord, Fin.castLE_refl, Fin.prod_ofFn]; rfl
  constructor
  · intro h
    have hd := congrArg Additive.toMul h
    rw [hval r hr, hval t ht] at hd
    intro p
    exact congrArg Fin.val (congrFun (e.injective hd) p)
  · intro h
    rw [Z.sliceValue_finRange, Z.sliceValue_finRange]
    exact Finset.sum_congr rfl (fun p _ => congrArg (fun v : ℕ =>
      v • Z.homogeneousMark c (layout.locate c p) (layout.locate_weight c p).ge) (h p))

end Erdos1160.Higman
