module

public import Erdos1160.HigmanSimsSelectedSecondPivotRows

import all Erdos1160.HigmanSimsBoundedSingleCoefficient

/-!
# Reading an exact pivot word from the stored chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] {n : ℕ} {layout : SimsWeightChartLayout n 1}

/-- A defining unit row identifies the actual inverse-first bracket lift. -/
theorem SimsStoredWeightChart.eq_mark_of_bracket_eq_single
    (X : SimsStoredWeightChart G layout (List.finRange n)) {p q t : Fin n} (hpq : p < q)
    (hrow : X.bracket p q = fun w => if w = t then 1 else 0) :
    inverseFirstCommutator (X.actual.mark p : G) (X.actual.mark q : G) = (X.actual.mark t : G) := by
  have h := X.bracket_realized p q hpq
  rw [hrow, simsEvalStoredCoefficientWord_single] at h
  simpa only [inverseFirstCommutator, map_commutatorElement, map_inv, Subgroup.subtype_apply]
    using congrArg (simsWeightSubgroup G 1).subtype h

end Erdos1160.Higman
