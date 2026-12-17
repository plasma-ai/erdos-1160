module

public import Erdos1160.HigmanSimsActualChartBracketAssembly
public import Erdos1160.HigmanSimsChartCodeCount

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Recovering complete chart words from successive excesses
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {G H : Type*} [Group G] [Group H]

/-- A common leading bracket and recovery at each positive excess
determine all the ordered commutator rows. -/
theorem SimsStoredWeightChart.bracket_eq_of_excess_recovery
    {n cut : ℕ} {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (hblocks : ∀ j, j < cut →
      List.ofFn (X.actual.radixExponent j) = List.ofFn (Y.actual.radixExponent j))
    (hpower : X.power = Y.power) (hweight : ∀ c, layout.weight c < cut)
    (hleading : ∀ a b, a < b → ∀ c, layout.weight a + layout.weight b = layout.weight c →
      X.bracket a b c = Y.bracket a b c)
    (hstep : ∀ ξ, 0 < ξ → ξ < cut → SimsStoredChartPrefix X Y cut ξ →
      ∀ a b, a < b → ∀ c, layout.weight a + layout.weight b ≤ layout.weight c →
        layout.weight c - (layout.weight a + layout.weight b) = ξ →
          X.bracket a b c = Y.bracket a b c) :
    ∀ a b, a < b → ∀ c, X.bracket a b c = Y.bracket a b c := by
  have hagree (ξ : ℕ) : SimsStoredChartPrefix X Y cut ξ := by
    induction ξ with
    | zero =>
      refine ⟨fun j _ hj => hblocks j hj, hpower, ?_⟩
      intro a b hab c hc hlt
      exact (Nat.not_lt_zero _ hlt).elim
    | succ ξ ih =>
      refine ⟨ih.layer_blocks, ih.power, ?_⟩
      intro a b hab c hc hlt
      by_cases hearly : layout.weight c - (layout.weight a + layout.weight b) < ξ
      · exact ih.bracket a b hab c hc hearly
      have hξ : layout.weight c - (layout.weight a + layout.weight b) = ξ := by omega
      by_cases hzero : ξ = 0
      · exact hleading a b hab c (by omega)
      · have hcut := hweight c
        exact hstep ξ (Nat.pos_of_ne_zero hzero) (by omega) ih a b hab c hc hξ
  intro a b hab c
  by_cases hc : layout.weight a + layout.weight b ≤ layout.weight c
  · have hcut := hweight c
    exact (hagree cut).bracket a b hab c hc (by omega)
  · exact (X.bracket_weight a b c (Nat.lt_of_not_ge hc)).trans
      (Y.bracket_weight a b c (Nat.lt_of_not_ge hc)).symm

/-- Finite prefix families with a bounded number of extensions at each
step have at most the product of the extension bounds per initial code. -/
theorem card_simsPrefixFamilies_le {P : ℕ → Type*} [∀ j, Finite (P j)]
    (restrict : ∀ j, P (j + 1) → P j) (bound : ℕ → ℕ) (n : ℕ)
    (hbound : ∀ j, j < n → ∀ p : P j, Nat.card {q : P (j + 1) // restrict j q = p} ≤ bound j) :
    Nat.card (P n) ≤ Nat.card (P 0) * ∏ j ∈ Finset.range n, bound j := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let : Fintype (P n) := Fintype.ofFinite _
    have hfibre : Nat.card (P (n + 1)) ≤ Nat.card (P n) * bound n := calc
      _ = Nat.card (Σ p : P n, {q : P (n + 1) // restrict n q = p}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv (restrict n))).symm
      _ = ∑ p : P n, Nat.card {q : P (n + 1) // restrict n q = p} := Nat.card_sigma
      _ ≤ ∑ _p : P n, bound n := Finset.sum_le_sum fun p _ => hbound n (Nat.lt_succ_self _) p
      _ = _ := by rw [Nat.card_eq_fintype_card]; simp
    apply hfibre.trans
    rw [Finset.prod_range_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (ih fun j hj => hbound j (hj.trans (Nat.lt_succ_self n)))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsStoredWeightChart.bracket_eq_of_excess_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsStoredWeightChart.bracket_eq_of_excess_recovery

/--
info: 'Erdos1160.Higman.card_simsPrefixFamilies_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsPrefixFamilies_le
