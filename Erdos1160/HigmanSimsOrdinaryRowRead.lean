module

public import Erdos1160.HigmanSimsReferenceRowValue

import all Erdos1160.HigmanSimsReferenceRowValue
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The ordinary homogeneous read of a stored bracket row
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] {n i j : ℕ}
variable {L : SimsWeightChartLayout n 1} {ord : List (Fin n)}

/-- The ordinary bracket of two actual marks reads their stored row in
the consecutive factor at the sum of the two weights. -/
theorem SimsStoredWeightChart.homogeneousBracket_eq_sliceValue
    (X : SimsStoredWeightChart G L ord) (p q : Fin n)
    (hpq : p < q) (hp : L.weight p = i) (hq : L.weight q = j) :
    simsRightHomogeneousBracket G i j (X.actual.homogeneousMark i p hp.ge)
      (X.actual.homogeneousMark j q hq.ge) =
        X.actual.sliceValue (i + j) ord (X.bracket p q) := by
  have hi : 0 < i := Nat.zero_lt_one.trans_le ((L.min_weight p).trans_eq hp)
  have hj : 0 < j := Nat.zero_lt_one.trans_le ((L.min_weight q).trans_eq hq)
  let x : simsWeightSubgroup G i :=
    ⟨X.actual.mark p, simsWeightSubgroup_antitone hp.ge (X.actual.mark_weight p)⟩
  let y : simsWeightSubgroup G j :=
    ⟨X.actual.mark q, simsWeightSubgroup_antitone hq.ge (X.actual.mark_weight q)⟩
  change simsRightHomogeneousBracket G i j
      (Additive.ofMul (simsWeightStripMap G i (i + 1) x))
      (Additive.ofMul (simsWeightStripMap G j (j + 1) y)) = _
  rw [simsRightHomogeneousBracket_actual_inverseFirst hi hj x y]
  apply Additive.toMul.injective
  apply Subtype.ext
  let m := i + j
  let Q := simsWeightProjection G (m + 1)
  let E := (simsWeightStrip G m (m + 1)).subtype
  change Q (inverseFirstCommutator (X.actual.mark p : G) (X.actual.mark q : G)) =
    E (X.actual.sliceValue m ord (X.bracket p q)).toMul
  have hletter (a : Fin n) :
      E ((X.bracket p q a) • X.actual.sliceMark m a).toMul =
        Q (X.actual.mark a : G) ^ X.bracket p q a := by
    rw [toMul_nsmul, map_pow]
    by_cases ha : m ≤ L.weight a
    · have he : X.actual.sliceMark m a = X.actual.homogeneousMark m a ha :=
        dite_eq_left ha
      exact congrArg (fun t : SimsReadAddLayer G m => E t.toMul ^ X.bracket p q a) he
    · have hz : X.bracket p q a = 0 :=
        X.bracket_weight p q a (by simpa only [hp, hq, m] using lt_of_not_ge ha)
      simp only [hz, pow_zero]
  rw [simsStoredBracket_real_prod X p q hpq, SimsActualWeightChart.sliceValue]
  simp only [map_list_prod, map_pow, toMul_list_sum, List.map_map, Function.comp_def]
  exact congrArg (fun f : Fin n → G ⧸ simsWeightSubgroup G (m + 1) => (ord.map f).prod)
    (funext fun a => (hletter a).symm)

end Erdos1160.Higman
