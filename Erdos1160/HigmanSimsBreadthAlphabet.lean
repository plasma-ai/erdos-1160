module

public import Erdos1160.HigmanSimsBreadthFeasibility
public import Erdos1160.HigmanSimsPrescribedNumerics

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite breadth profiles of marked Sims charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- At each positive weight record the breadth between its layer and its
successor. The smaller of the two layer heights bounds that breadth. -/
abbrev SimsBreadthAlphabet (h : ℕ → ℕ) (c : ℕ) :=
  (i : Finset.Icc 1 c) → Fin (min (h i.val) (h (i.val + 1)) + 1)

def SimsBreadthAlphabet.decode {h : ℕ → ℕ} {c : ℕ} (b : SimsBreadthAlphabet h c)
    (i : ℕ) : ℕ :=
  if hi : i ∈ Finset.Icc 1 c then (b ⟨i, hi⟩).val else 0

theorem card_simsBreadthAlphabet_le (h : ℕ → ℕ) (c : ℕ) :
    Nat.card (SimsBreadthAlphabet h c) ≤ 2 ^ ∑ i ∈ Finset.Icc 1 c, h i := by
  classical
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : Finset.Icc 1 c, 2 ^ h i.val := by
      apply Finset.prod_le_prod
      intro i _
      rw [Nat.card_fin]
      exact (Nat.succ_le_succ (min_le_left _ _)).trans
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := h i.val)))
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]

variable {G : Type*} [Group G] [Finite G] {n s : ℕ} {L : SimsWeightChartLayout n 1}

/-- Record every positive-weight breadth used by the fixed-profile theorem. -/
noncomputable def SimsCurrentSites.breadthCode (P : SimsCurrentSites L s)
    (X : SimsActualWeightChart G L) (c : ℕ) :
    SimsBreadthAlphabet (fun i => ∑ j, X.radixExponent i j) c :=
  fun i => ⟨P.breadth X i.val,
    Nat.lt_succ_of_le (P.breadth_le_min X (Finset.mem_Icc.mp i.property).1)⟩

theorem SimsCurrentSites.decode_breadthCode (P : SimsCurrentSites L s)
    (X : SimsActualWeightChart G L) {c i : ℕ} (hc : ∀ p, L.weight p ≤ c) (hi : 0 < i) :
    (P.breadthCode X c).decode i = P.breadth X i := by
  by_cases h : i ≤ c
  · have hm : i ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr ⟨hi, h⟩
    simp [SimsBreadthAlphabet.decode, SimsCurrentSites.breadthCode, hm]
  · have hz : (∑ j, X.radixExponent i j) = 0 := by
      let : IsEmpty (Fin (L.layerSize i)) := ⟨fun j => by
        have hj := hc (L.locate i j)
        rw [L.locate_weight i j] at hj
        exact h hj⟩
      simp
    have hb : P.breadth X i = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact ((P.breadth_le_min X hi).trans (min_le_left _ _)).trans_eq hz
    simp [SimsBreadthAlphabet.decode, Finset.mem_Icc, h, hb]

/-- At order `2^m`, all breadth coordinates cost at most `m` bits in total. -/
theorem SimsActualWeightChart.card_breadthAlphabet_le [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) {m c : ℕ} (hcard : Nat.card G = 2 ^ m)
    (hc : ∀ p, L.weight p ≤ c) :
    Nat.card (SimsBreadthAlphabet (fun i => ∑ j, X.radixExponent i j) c) ≤ 2 ^ m := by
  exact (card_simsBreadthAlphabet_le _ c).trans_eq
    (congrArg (fun e => 2 ^ e) (X.sum_heights_eq_of_card hcard hc))

end Erdos1160.Higman
