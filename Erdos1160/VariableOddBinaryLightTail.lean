module

public import Erdos1160.VariableOddBinaryLightArithmetic
public import Erdos1160.VariableOddCoreCount
public import Erdos1160.VariableOddCoreRange
public import Erdos1160.VariableOddCoreCoefficient
public import Erdos1160.RelativeDyadicGapCount

import Erdos1160.OddParts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing relative count when the dyadic gap exceeds the binary exponent -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The odd part can grow quadratically in the dyadic gap on the binary-light range. -/
def VariableOddBinaryLightOrder (m n : ℕ) : Prop :=
  let a := n.factorization 2
  let t := m - (a + 1)
  a < t ∧ 128 * oddPart n ≤ t ^ 2

private theorem exists_powerUpperBound_zero {M C : ℕ} (hpower : PowerUpperBound M C) :
    ∃ C' : ℕ, PowerUpperBound 0 C' := by
  classical
  let d (a : ℕ) := (2 : ℝ) ^ (higmanExponent (a + 1) - a)
  let c (a : ℕ) := ⌈(g (2 ^ a) : ℝ) / d a⌉₊
  let C' := max C ((range M).sup c)
  refine ⟨C', fun a _ => ?_⟩
  by_cases hM : M ≤ a + 1
  · exact (hpower a hM).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (le_max_left C ((range M).sup c))) (by positivity))
  · have hmem : a ∈ range M := mem_range.mpr (by omega)
    have hc : (c a : ℝ) ≤ C' := by
      exact_mod_cast (Finset.le_sup (f := c) hmem).trans (le_max_right C ((range M).sup c))
    have hd : 0 < d a := by dsimp [d]; positivity
    apply (div_le_iff₀ hd).mp
    exact (Nat.le_ceil ((g (2 ^ a) : ℝ) / d a)).trans hc

open Classical in
/-- All groups on this expanding binary-light range have vanishing relative count. -/
theorem eventually_mul_sum_variable_odd_binary_light_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with VariableOddBinaryLightOrder m n, g n) ≤ g (2 ^ m) := by
  obtain ⟨C', hpower'⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_ge_atTop (L * C' + 8194)] with m hm
  let S := (Ico 1 (2 ^ m)).filter (VariableOddBinaryLightOrder m)
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hI, hR⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hI
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      let s := q.log2 + 1
      have hq := odd_oddPart (by omega : n ≠ 0)
      have he : 2 ^ a * q = n := two_pow_mul_oddPart n
      have hlt : a < m := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        exact ((Nat.le_mul_of_pos_right _ hq.pos).trans_eq he).trans_lt hnm
      have hmt : a + 1 + t = m := by dsimp [t]; omega
      change a < t ∧ 128 * q ≤ t ^ 2 at hR
      obtain ⟨hat, hqt⟩ := hR
      have ht : 4096 ≤ t := by omega
      have hs : s ^ 2 ≤ t := variable_odd_core_log_square_le (a := t) (q := q) (t := t) ht hq.pos
        ⟨by omega, le_rfl, (show 64 * q ≤ 128 * q by omega).trans (hqt.trans_eq (pow_two t))⟩
      have hz := variable_odd_core_coefficient_le_two_pow (a := a) hq
      have hgap := variable_odd_binary_light_cost_le_gap (a := a) (q := q) (s := s) hat.le
        (by omega) hqt hs
      apply count_le_of_relative_dyadic_gap hpower' (Nat.zero_le _) (by omega)
        ((by omega : L * C' ≤ m).trans (Nat.lt_two_pow_self (n := m)).le)
        (he ▸ (g_variable_odd_core_le (a := a) hq).trans (Nat.mul_le_mul_left _ hz))
      simpa only [s, hmt, Nat.add_assoc] using hgap
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_variable_odd_binary_light_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_variable_odd_binary_light_le
