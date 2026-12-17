module

public import Erdos1160.HigmanSimsProfileBreadth
public import Erdos1160.HigmanSimsRealizedPrefixes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

meta import Lean.Elab.Tactic.Omega

/-!
# The binary exponent of the realized positive-excess fiber bound
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {R : Type*} [Group R] [Finite R] {n s : ℕ} {L : SimsWeightChartLayout n 1}

namespace SimsCurrentSites

/-- The fixed-profile bit count of the paid arrays and the outside kernels. -/
noncomputable def positiveExcessCost (P : SimsCurrentSites L s) (Z : SimsActualWeightChart R L) (ξ : ℕ) : ℕ :=
  let h := fun j => ∑ t, Z.radixExponent j t
  let Q := (L.layerSize 1 - s).choose 2
  let A := (L.layerSize 1).choose 2 - Q - L.layerSize 2
  let F := (simsSelectedThirdPositions P.b).card - L.layerSize 3
  h (2 + ξ) * A + (h (3 + ξ) * F + ∑ p : SimsCurrentSites.Higher L, h (L.weight p.val + 1 + ξ) * s) +
    (h (2 + ξ) - P.breadth Z (2 + ξ)) * Q

/-- Reindex the paid higher rows by the actual weight of their first endpoint. -/
theorem sum_higher_by_weight (c : ℕ) (hc : ∀ p, L.weight p ≤ c) (f : ℕ → ℕ) :
    (∑ p : SimsCurrentSites.Higher L, f (L.weight p.val)) =
      ∑ j ∈ Finset.Icc 3 c, L.layerSize j * f j := by
  classical
  let w := fun p : SimsCurrentSites.Higher L => L.weight p.val
  have hmaps (p : SimsCurrentSites.Higher L) (_ : p ∈ Finset.univ) : w p ∈ Finset.Icc 3 c :=
    Finset.mem_Icc.mpr ⟨p.property, hc p.val⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps f]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const, nsmul_eq_mul]
  let fiber := Finset.univ.filter (fun p : SimsCurrentSites.Higher L => w p = j)
  let locate (p : Fin (L.layerSize j)) : fiber :=
    ⟨⟨L.locate j p, (L.locate_weight j p).symm ▸ (Finset.mem_Icc.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.locate_weight j p⟩⟩
  have hlocate : Function.Bijective locate := by
    refine ⟨fun a b hab => (L.locate j).injective (congrArg (fun p : fiber => p.val.val) hab), ?_⟩
    intro p
    obtain ⟨a, ha⟩ := L.locate_of_weight (Finset.mem_filter.mp p.property).2
    exact ⟨a, Subtype.ext (Subtype.ext ha)⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective locate hlocate)
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  rw [← hcard]
  simp

/-- Book the saved bits separately from the unrefined count of current rows. -/
theorem positiveExcessCost_add_credit (P : SimsCurrentSites L s) (Z : SimsActualWeightChart R L) (ξ : ℕ) :
    let h := fun j => ∑ t, Z.radixExponent j t
    let Q := (L.layerSize 1 - s).choose 2
    let F := (simsSelectedThirdPositions P.b).card - L.layerSize 3
    P.positiveExcessCost Z ξ + P.breadth Z (2 + ξ) * Q =
      h (2 + ξ) * ((L.layerSize 1).choose 2 - L.layerSize 2) +
      (h (3 + ξ) * F + ∑ p : SimsCurrentSites.Higher L, h (L.weight p.val + 1 + ξ) * s) := by
  classical
  intro h Q F
  let D := (L.layerSize 1).choose 2
  let r := L.layerSize 2
  have hr : r ≤ D - Q := by
    have hc := Nat.card_le_card_of_injective P.secondSite P.secondSite.injective
    simpa only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint] using hc
  have hQ : Q ≤ D := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  have hrows : D - Q - r + Q = D - r := by omega
  have hb : P.breadth Z (2 + ξ) ≤ h (2 + ξ) := (P.breadth_spec Z (by omega)).1
  have hsave : (h (2 + ξ) - P.breadth Z (2 + ξ)) * Q + P.breadth Z (2 + ξ) * Q = h (2 + ξ) * Q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hb]
  change h (2 + ξ) * (D - Q - r) +
    (h (3 + ξ) * F + ∑ p : SimsCurrentSites.Higher L, h (L.weight p.val + 1 + ξ) * s) +
    (h (2 + ξ) - P.breadth Z (2 + ξ)) * Q + P.breadth Z (2 + ξ) * Q = _
  rw [Nat.add_assoc (_ + _), hsave, Nat.add_right_comm, ← Nat.mul_add, hrows]

/-- The weighted positive-excess identity used in the depth product.
Weights beyond the last stored layer contribute zero. -/
theorem positiveExcessCost_add_credit_of_lastWeight (P : SimsCurrentSites L s)
    (Z : SimsActualWeightChart R L) (c : ℕ) (hc : ∀ p, L.weight p ≤ c) (ξ : ℕ) :
    let h := fun j => ∑ t, Z.radixExponent j t
    let Q := (L.layerSize 1 - s).choose 2
    let A := (L.layerSize 1).choose 2 - L.layerSize 2
    let a := fun j => if j = 2 then (simsSelectedThirdPositions P.b).card - L.layerSize 3 else s * L.layerSize j
    P.positiveExcessCost Z ξ + Q * P.breadth Z (2 + ξ) =
      A * h (2 + ξ) + ∑ j ∈ Finset.Ico 2 (c - ξ), a j * h (j + 1 + ξ) := by
  classical
  intro h Q A a
  let F := (simsSelectedThirdPositions P.b).card - L.layerSize 3
  have hzero (j : ℕ) (hj : c < j) : h j = 0 := by
    let : IsEmpty (Fin (L.layerSize j)) := ⟨fun p => by
      have hw := hc (L.locate j p)
      rw [L.locate_weight] at hw
      exact (Nat.not_le_of_lt hj hw).elim⟩
    simp [h]
  have hsubset : Finset.Ico 3 (c - ξ) ⊆ Finset.Icc 3 c := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁, by omega⟩
  have htrim :
      (∑ j ∈ Finset.Ico 3 (c - ξ), L.layerSize j * (h (j + 1 + ξ) * s)) =
        ∑ j ∈ Finset.Icc 3 c, L.layerSize j * (h (j + 1 + ξ) * s) := by
    apply Finset.sum_subset hsubset
    intro j hj hnot
    have hj₃ := (Finset.mem_Icc.mp hj).1
    have htop : c - ξ ≤ j := Nat.le_of_not_gt (fun hlt => hnot (Finset.mem_Ico.mpr ⟨hj₃, hlt⟩))
    rw [hzero (j + 1 + ξ) (by omega), Nat.zero_mul, Nat.mul_zero]
  have hdepth :
      (∑ j ∈ Finset.Ico 2 (c - ξ), a j * h (j + 1 + ξ)) =
        h (3 + ξ) * F + ∑ j ∈ Finset.Ico 3 (c - ξ), L.layerSize j * (h (j + 1 + ξ) * s) := by
    by_cases h₂ : 2 < c - ξ
    · rw [Finset.sum_eq_sum_Ico_succ_bot h₂]
      simp only [a, ite_eq_left rfl, show 2 + 1 = 3 by decide]
      rw [show (simsSelectedThirdPositions P.b).card - L.layerSize 3 = F from rfl, Nat.mul_comm F]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj₃ := (Finset.mem_Ico.mp hj).1
      have hj₂ : j ≠ 2 := by omega
      rw [show (if j = 2 then F else s * L.layerSize j) = s * L.layerSize j from ite_eq_right hj₂]
      ac_rfl
    · rw [Finset.Ico_eq_empty_of_le (by omega : c - ξ ≤ 2),
        Finset.Ico_eq_empty_of_le (by omega : c - ξ ≤ 3), Finset.sum_empty, Finset.sum_empty,
        hzero (3 + ξ) (by omega), Nat.zero_mul, Nat.zero_add]
  rw [Nat.mul_comm Q, P.positiveExcessCost_add_credit]
  change h (2 + ξ) * A + (h (3 + ξ) * F +
    ∑ p : SimsCurrentSites.Higher L, h (L.weight p.val + 1 + ξ) * s) = _
  rw [sum_higher_by_weight c hc (fun j => h (j + 1 + ξ) * s), ← htrim, hdepth, Nat.mul_comm A]

end SimsCurrentSites

namespace SimsCurrentWitness

/-- The realized fiber bound in powers of two, with a common reference for every prefix. -/
theorem card_currentFiber_le_two_pow_cost [Group.IsNilpotent R] {P : SimsCurrentSites L s}
    {Z : SimsStoredWeightChart R L (List.finRange n)} (W : SimsCurrentWitness P Z 1) {ξ : ℕ} (hξ : 0 < ξ) :
    Nat.card (SimsRealizedCurrentFiber P W.chart ξ) ≤ 2 ^ P.positiveExcessCost Z.actual ξ := by
  apply (W.card_currentFiber_le_profile hξ).trans_eq
  rw [card_simsCurrentInside, SimsCurrentSites.positiveExcessCost]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add]

end SimsCurrentWitness

/-- A fixed leading profile pays the sum of the realized positive-excess costs. -/
theorem SimsRealizedBracketPrefix.card_le_two_pow_sum_cost {G : Type} [Group G] [Finite G]
    [Group.IsNilpotent G] (P : SimsCurrentSites L s) (Z : SimsStoredWeightChart G L (List.finRange n)) (k : ℕ) :
    Nat.card (SimsRealizedBracketPrefix P Z k) ≤
      2 ^ ∑ j ∈ Finset.range k, P.positiveExcessCost Z.actual (j + 1) :=
  (card_le_currentFiber_product (fun j => 2 ^ P.positiveExcessCost Z.actual (j + 1)) k
    (fun j _ W => W.card_currentFiber_le_two_pow_cost (Nat.succ_pos j))).trans_eq
      (Finset.prod_pow_eq_pow_sum _ _ _)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsCurrentSites.positiveExcessCost_add_credit_of_lastWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsCurrentSites.positiveExcessCost_add_credit_of_lastWeight

/--
info: 'Erdos1160.Higman.SimsRealizedBracketPrefix.card_le_two_pow_sum_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsRealizedBracketPrefix.card_le_two_pow_sum_cost
