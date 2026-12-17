module

public import Erdos1160.BinaryLinearCoreCensus
public import Erdos1160.RelativeDyadicGapCount
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vanishing relative count for canonical quotients with small binary generator matrices -/

@[expose] public section

open Finset Filter

namespace Erdos1160

def binaryCoreMatrixBudget (a t : ℕ) : ℕ := (max a t) ^ 2 * t / 64

/-- The binary matrix census fits either the quadratic relative increment or the cubic increment. -/
private theorem binary_core_matrix_gap {a t s : ℕ} (ht : 256 ≤ t) (hs : s ≤ t) :
    ((2 * a + binaryCoreMatrixBudget a t + a ^ 2 + a * (s + 3) : ℕ) : ℝ) +
      2 * ((a + 1 + t : ℕ) : ℝ) ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  let w := max a t
  have hw₁ : (a : ℝ) ≤ w := by exact_mod_cast le_max_left a t
  have hw₂ : (t : ℝ) ≤ w := by exact_mod_cast le_max_right a t
  have hw₃ : (s : ℝ) ≤ w := (by exact_mod_cast hs : (s : ℝ) ≤ t).trans hw₂
  have htR : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have hbit : (binaryCoreMatrixBudget a t : ℝ) * 64 ≤ (w : ℝ) ^ 2 * t := by
    exact_mod_cast Nat.div_mul_le_self (w ^ 2 * t) 64
  have hc := mul_le_mul_of_nonneg_right htR (sq_nonneg (w : ℝ))
  have hl := mul_le_mul_of_nonneg_right (htR.trans hw₂) (Nat.cast_nonneg (α := ℝ) w)
  have hsq := mul_le_mul hw₁ hw₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod := mul_le_mul hw₁ hw₃ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hgap : (w : ℝ) ^ 2 * t / 27 ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
    by_cases hta : t ≤ a
    · rw [show w = a from max_eq_left hta]
      apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
      nlinarith only [show 0 ≤ (a : ℝ) ^ 2 * t by positivity]
    · rw [show w = t from max_eq_right (by omega), ← pow_succ]
      exact higmanExponent_add_cubic_gap_ge a t (by omega)
  apply le_trans _ hgap
  push_cast
  nlinarith only [hw₁, hw₂, htR, hl, hbit, hc, hsq, hprod]

/-- The actual binary-core quotient has a faithful representation within the row's matrix budget. -/
def BinaryLinearCoreClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m - (a + 1)
  256 ≤ t ∧ HasBinaryCoreTerminalIn (HasBudgetedBinaryRepresentation a (binaryCoreMatrixBudget a t)) G

theorem eventually_mul_sum_binary_linear_core_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (BinaryLinearCoreClass m n) n) ≤ g (2 ^ m) := by
  classical
  obtain ⟨C', hpower'⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_ge_atTop (L * C' + 7)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (BinaryLinearCoreClass m n) n
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ I, L * 2 ^ m * F n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ I, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hn
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      by_cases ht : 256 ≤ t
      · have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hlt : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryRepresentation a (binaryCoreMatrixBudget a t))) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryRepresentation a (binaryCoreMatrixBudget a t))) n ≤ _ from
          he ▸ gWith_binary_core_budgeted_representation_le (a := a) hq (binaryCoreMatrixBudget a t))
        apply class_count_le_of_relative_dyadic_gap hpower' (Nat.zero_le _) (by omega)
          ((by omega : L * C' ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using binary_core_matrix_gap (a := a) ht hs
      · have hc (G : FiniteGrp.{0}) : ¬ BinaryLinearCoreClass m n G := fun h => ht h.1
        simp [F, gWith, hc]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_binary_linear_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_binary_linear_core_le
