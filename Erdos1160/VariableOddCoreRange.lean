module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The variable odd-part range covers every large diagonal with equal binary exponent and odd part -/

@[expose] public section

namespace Erdos1160

/-- The odd part may grow linearly in the product of the binary exponent and its dyadic height gap. -/
def VariableOddCoreRange (a q t : ℕ) : Prop := 165 ≤ t ∧ t ≤ a ∧ 64 * q ≤ a * t

private theorem four_log_square_le_two_pow (k : ℕ) (hk : 12 ≤ k) : (2 * (k + 1)) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith only [ih, Nat.mul_le_mul hk hk]

/-- The logarithmic size condition follows from the range on every sufficiently large binary exponent. -/
theorem variable_odd_core_log_square_le {a q t : ℕ} (ha : 4096 ≤ a) (hq : 0 < q) (h : VariableOddCoreRange a q t) :
    (q.log2 + 1) ^ 2 ≤ a := by
  obtain ⟨_, ht, hqt⟩ := h
  have hq₂ : q ≤ a * a := (by omega : q ≤ 64 * q).trans (hqt.trans (Nat.mul_le_mul_left a ht))
  have hpow : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have hlog : q.log2 < 2 * (a.log2 + 1) := by
    apply (Nat.log2_lt hq.ne').mpr
    rw [Nat.mul_comm, pow_mul, pow_two]
    exact hq₂.trans_lt (Nat.mul_lt_mul_of_lt_of_le hpow hpow.le (by omega))
  have hk : 12 ≤ a.log2 := (Nat.le_log2 (by omega : a ≠ 0)).mpr ha
  exact (Nat.pow_le_pow_left (by omega : q.log2 + 1 ≤ 2 * (a.log2 + 1)) 2).trans
    ((four_log_square_le_two_pow _ hk).trans (Nat.log2_self_le (by omega : a ≠ 0)))

/-- On every odd part above the absolute threshold, the first dyadic interval after `2^q q` is included. -/
theorem variable_odd_core_range_equal_exponent {q : ℕ} (h : 2 ^ 165 ≤ q) :
    VariableOddCoreRange q q q.log2 ∧ 2 ^ q * q < 2 ^ (q + 1 + q.log2) ∧ ¬ 3 * q ≤ q := by
  have hq : 0 < q := (Nat.two_pow_pos 165).trans_le h
  have h₁ := (Nat.le_log2 hq.ne').mpr h
  have h₂ : q.log2 ≤ q := (Nat.le_of_lt (Nat.lt_two_pow_self (n := q.log2))).trans (Nat.log2_self_le hq.ne')
  refine ⟨⟨h₁, h₂, ?_⟩, ?_, by omega⟩
  · rw [Nat.mul_comm q]
    exact Nat.mul_le_mul_right q (by omega)
  · rw [show q + 1 + q.log2 = q + (q.log2 + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos q)

end Erdos1160
