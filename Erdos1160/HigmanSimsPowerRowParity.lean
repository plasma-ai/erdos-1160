module

public import Erdos1160.HigmanSimsReferenceDigits

import all Erdos1160.HigmanSimsReferenceRowValue
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs

meta import Lean.Elab.Tactic.Omega

/-!
# Parity of the same-layer digits of an actual power row
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped BigOperators

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] {n i : ℕ}
variable {L : SimsWeightChartLayout n 1} {ord : List (Fin n)}

/-- The consecutive projection of the powered mark is the read of its
stored power row. All coefficients below the mark's weight vanish. -/
theorem SimsStoredWeightChart.power_eq_sliceValue
    (X : SimsStoredWeightChart G L ord) (p : Fin n) (hp : L.weight p = i) :
    X.actual.rawRadix p • X.actual.homogeneousMark i p hp.ge =
      X.actual.sliceValue i ord (X.power p) := by
  have hpower : (X.actual.mark p : G) ^ X.actual.rawRadix p =
      (ord.map fun a => (X.actual.mark a : G) ^ X.power p a).prod := by
    have h := (X.power_realized p).trans (simsBracketStored_prod X.actual.mark ord (X.power p))
    have he := congrArg (simsWeightSubgroup G 1).subtype h
    simpa only [map_pow, map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply] using he
  apply Additive.toMul.injective
  apply Subtype.ext
  let Q := simsWeightProjection G (i + 1)
  let E := (simsWeightStrip G i (i + 1)).subtype
  change E (X.actual.rawRadix p • X.actual.homogeneousMark i p hp.ge).toMul =
    E (X.actual.sliceValue i ord (X.power p)).toMul
  rw [toMul_nsmul, map_pow E]
  change Q (X.actual.mark p : G) ^ X.actual.rawRadix p = _
  have hletter (a : Fin n) :
      E (X.power p a • X.actual.sliceMark i a).toMul =
        Q (X.actual.mark a : G) ^ X.power p a := by
    rw [toMul_nsmul, map_pow E]
    by_cases ha : i ≤ L.weight a
    · have he : X.actual.sliceMark i a = X.actual.homogeneousMark i a ha :=
        dite_eq_left ha
      exact congrArg (fun t : SimsReadAddLayer G i => E t.toMul ^ X.power p a) he
    · have hz : X.power p a = 0 := by
        by_contra h
        exact ha (hp.symm.le.trans (L.antitone_weight (X.power_support p a h).le))
      simp only [hz, pow_zero]
  rw [← map_pow Q, hpower, SimsActualWeightChart.sliceValue]
  simp only [map_list_prod, map_pow, toMul_list_sum, List.map_map, Function.comp_def]
  exact congrArg (fun f : Fin n → G ⧸ simsWeightSubgroup G (i + 1) => (ord.map f).prod)
    (funext fun a => (hletter a).symm)

/-- When the ordered layer marks project to a binary basis, every normalized
same-layer power digit is even. The powered mark has positive radix exponent. -/
theorem SimsStoredWeightChart.sameLayerPower_even [Group.IsNilpotent G]
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (X : SimsStoredWeightChart G L (List.finRange n))
    (π : SimsReadAddLayer G i →+ V) (B : Module.Basis (Fin (L.layerSize i)) (ZMod 2) V)
    (hB : ∀ a, π (X.actual.homogeneousMark i (L.locate i a) (L.locate_weight i a).ge) = B a)
    (p q : Fin (L.layerSize i)) (hp : 0 < X.actual.radixExponent i p) :
    Even (X.power (L.locate i p) (L.locate i q)) := by
  have hi : 1 ≤ i := (L.min_weight (L.locate i p)).trans_eq (L.locate_weight i p)
  have h := congrArg π (X.power_eq_sliceValue (L.locate i p) (L.locate_weight i p))
  rw [X.actual.rawRadix_locate i hi p, X.actual.sliceValue_finRange] at h
  have he : ((2 ^ X.actual.radixExponent i p : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hp.ne']
  simp only [map_nsmul, map_sum, hB, ← Nat.cast_smul_eq_nsmul (ZMod 2), he, zero_smul] at h
  exact ZMod.natCast_eq_zero_iff_even.mp
    (Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun a => (X.power (L.locate i p) (L.locate i a) : ZMod 2)) h.symm q)

/-- Even digits below (2^{r+1}) form an alphabet of size (2^r). -/
theorem card_simsEvenPowerDigits (r : ℕ) :
    Nat.card {a : Fin (2 ^ (r + 1)) // Even a.val} = 2 ^ r := by
  let e : {a : Fin (2 ^ (r + 1)) // Even a.val} ≃ Fin (2 ^ r) :=
    { toFun := fun a => ⟨a.val.val / 2, by
        have h : a.val.val < 2 ^ r * 2 := a.val.isLt.trans_eq (pow_succ 2 r)
        omega⟩
      invFun := fun a => ⟨⟨a.val + a.val, by
        have h := a.isLt
        rw [pow_succ]
        omega⟩, ⟨a.val, rfl⟩⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Fin.ext
        change a.val.val / 2 + a.val.val / 2 = a.val.val
        have h := Nat.even_iff.mp a.property
        omega
      right_inv := by
        intro a
        apply Fin.ext
        change (a.val + a.val) / 2 = a.val
        omega }
  rw [Nat.card_congr e, Nat.card_fin]

end Erdos1160.Higman
