module

public import Erdos1160.BinaryCoreMixedActionCensus
import all Erdos1160.BinaryLinearCoreTail
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Ring

/-! # The eventual relative count for binary cores detected by two actions -/

public section

open Finset Filter
namespace Erdos1160

theorem eventually_mul_sum_binary_core_mixed_action_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (BinaryCoreMixedActionClass m n) n) ≤ g (2 ^ m) := by
  classical
  obtain ⟨C', hpower'⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_ge_atTop (L * C' + 7)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (BinaryCoreMixedActionClass m n) n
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
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryProduct a (binaryCoreMatrixBudget a t))) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryProduct a (binaryCoreMatrixBudget a t))) n ≤ _ from
          he ▸ gWith_binary_core_budgeted_product_le (a := a) hq (binaryCoreMatrixBudget a t))
        apply class_count_le_of_relative_dyadic_gap hpower' (Nat.zero_le _) (by omega)
          ((by omega : L * C' ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using binary_core_matrix_gap (a := a) ht hs
      · have hc (G : FiniteGrp.{0}) : ¬ BinaryCoreMixedActionClass m n G := fun h => ht h.1
        simp [F, gWith, hc]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_binary_core_mixed_action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_binary_core_mixed_action_le
