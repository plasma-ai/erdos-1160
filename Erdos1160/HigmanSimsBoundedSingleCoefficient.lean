module

public import Erdos1160.HigmanSimsGlobalChartCollection

import all Erdos1160.HigmanSimsGlobalChartCollection
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Uniqueness of bounded rows and their single-generator specialization
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] {n k : ℕ} {layout : SimsWeightChartLayout n k}

private theorem simsEvalStoredCoefficientWord_single (x : Fin n → G) (a : Fin n) :
    evalPowerWord x
      (simsStoredCoefficientWord (List.finRange n) (fun b => if b = a then 1 else 0)) = x a := by
  rw [simsEvalStoredCoefficientWord_finRange, List.ofFn_eq_map]
  rw [List.prod_map_eq_pow_single a]
  · rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange a)]
    simp
  · intro b hb _
    simp [hb]

/-- Bounded coefficient arrays with the same actual evaluation agree
coordinate by coordinate in the chart's original order. -/
theorem SimsActualWeightChart.boundedCoefficients_eq_of_eval_eq [Finite G] [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) (r s : Fin n → ℕ)
    (hr : ∀ i, r i < X.rawRadix i) (hs : ∀ i, s i < X.rawRadix i)
    (h : evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) r) =
      evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) s)) : r = s := by
  obtain ⟨E, hE, _⟩ := X.exists_normalForm_with_prefix_support
  let d (f : Fin n → ℕ) (hf : ∀ i, f i < X.rawRadix i) (i : Fin n) : Fin (X.rawRadix i) := ⟨f i, hf i⟩
  have hd (f : Fin n → ℕ) (hf : ∀ i, f i < X.rawRadix i) :
      E (d f hf) = evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) f) :=
    (hE (d f hf)).trans (simsEvalStoredCoefficientWord_finRange X.mark f).symm
  have he := E.injective ((hd r hr).trans (h.trans (hd s hs).symm))
  exact funext fun i => congrArg Fin.val (congrFun he i)

/-- If an actual stored commutator is one of the marked generators, its row
has coefficient one at that generator and zero everywhere else. -/
theorem SimsStoredWeightChart.bracket_eq_single_of_eq_mark [Finite G] [Group.IsNilpotent G]
    (Y : SimsStoredWeightChart G layout (List.finRange n)) {a b c : Fin n}
    (hab : a < b) (hc : 1 < Y.actual.rawRadix c)
    (hbound : ∀ j, Y.bracket a b j < Y.actual.rawRadix j)
    (hmark : inverseFirstCommutator (Y.actual.mark a) (Y.actual.mark b) = Y.actual.mark c) :
    Y.bracket a b = fun j => if j = c then 1 else 0 := by
  apply Y.actual.boundedCoefficients_eq_of_eval_eq _ _ hbound
  · intro j
    by_cases hj : j = c
    · subst j
      simpa using hc
    · simpa [hj] using Y.actual.rawRadix_pos j
  · exact ((Y.bracket_realized a b hab).symm.trans hmark).trans
      (simsEvalStoredCoefficientWord_single Y.actual.mark c).symm

end Erdos1160.Higman
