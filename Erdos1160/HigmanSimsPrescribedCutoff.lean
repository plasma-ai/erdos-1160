module

public import Erdos1160.HigmanSimsPrescribedNumerics
public import Erdos1160.HigmanSimsBreadthFeasibility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
meta import Lean.Elab.Tactic.Omega

/-!
# A uniform weight cutoff for prescribed Sims charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {G : Type} [Group G] [Finite G] {S : SimsPrescribedFirstSecond G}

/-- A prescribed chart is a realization of its own bounded rows at any excess. -/
def SimsPrescribedChart.selfWitness (C : SimsPrescribedChart S) [Group.IsNilpotent G] (ξ : ℕ) :
    SimsCurrentWitness C.sites C.chart ξ where
  carrier := G
  chart := C.chart
  prior := ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  boundedPower := C.bounded_power
  bounded := fun p q _ t => C.bounded_bracket p q t
  second := C.second
  third := C.third

/-- Every occupied weight has a positive height at each preceding weight. Their heights
sum to the exponent of the group order, which bounds every stored weight. -/
theorem SimsPrescribedChart.weight_le_of_card (C : SimsPrescribedChart S) {m : ℕ}
    (hcard : Nat.card G = 2 ^ m) (p : Fin C.size) : C.layout.weight p ≤ m := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
  let h := fun i => ∑ q, C.chart.actual.radixExponent i q
  let c := Finset.univ.sup C.layout.weight
  have hc (t : Fin C.size) : C.layout.weight t ≤ c := Finset.le_sup (f := C.layout.weight) (Finset.mem_univ t)
  have hsum : (∑ i ∈ Finset.Icc 1 c, h i) = m := C.chart.actual.sum_heights_eq_of_card hcard hc
  have hnext (i : ℕ) (hi : 0 < i) (hz : h i = 0) : h (i + 1) = 0 := by
    have hbound := (C.selfWitness 1).successorHeight_le hi
    have hb := (C.sites.breadth_le_min C.chart.actual hi).trans (min_le_left _ _)
    change C.sites.breadth C.chart.actual i ≤ h i at hb
    rw [hz] at hb
    rw [Nat.eq_zero_of_le_zero hb, Nat.mul_zero] at hbound
    exact Nat.eq_zero_of_le_zero hbound
  have htail (i : ℕ) (hi : 0 < i) (hz : h i = 0) (k : ℕ) : h (i + k) = 0 := by
    induction k with
    | zero => exact hz
    | succ k ih => exact hnext (i + k) (by omega) ih
  obtain ⟨j, _⟩ := C.layout.locate_cover p
  have hp := C.layout.min_weight p
  have hj : 0 < C.chart.actual.radixExponent (C.layout.weight p) j := by
    have he (w : ℕ) (hw : 0 < w) (q : Fin (C.layout.layerSize w)) : 0 < C.chart.actual.radixExponent w q := by
      cases w with
      | zero => omega
      | succ u => exact C.radix_pos u q
    exact he _ hp j
  have hpos : 0 < h (C.layout.weight p) :=
    hj.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hone (i : ℕ) (hi : i ∈ Finset.Icc 1 (C.layout.weight p)) : 1 ≤ h i := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have zero := htail i hi₁ hz (C.layout.weight p - i)
    rw [Nat.add_sub_of_le hi₂] at zero
    exact hpos.ne' zero
  calc
    _ = ∑ _i ∈ Finset.Icc 1 (C.layout.weight p), 1 := by simp
    _ ≤ ∑ i ∈ Finset.Icc 1 (C.layout.weight p), h i := Finset.sum_le_sum hone
    _ ≤ ∑ i ∈ Finset.Icc 1 c, h i := Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (hc p))
    _ = m := hsum

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.weight_le_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.weight_le_of_card
