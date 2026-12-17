module

public import Erdos1160.AbelianCount
public import Erdos1160.Hypotheses

/-!
# Splitting the upper bound for `g(2^n)`

The groups of order `2^n` are abelian or nonabelian. There are at most `(n + 1)^(n + 1)`
abelian ones, which is at most `2^(J(n+1) - n)` once `n ≥ 30`. So a bound of
`C * 2^(J(n+1) - n)` for the nonabelian groups gives `g(2^n) ≤ (C + 1) * 2^(J(n+1) - n)`.
-/

@[expose] public section

namespace Erdos1160

/-- `(n + 1)^(n + 1) ≤ 2^(J(n+1) - n)` for `n ≥ 30`. -/
theorem abelian_count_le_higman {n : ℕ} (hn : 30 ≤ n) :
    ((n + 1) ^ (n + 1) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  have hnat : (n + 1) ^ (n + 1) ≤ 2 ^ ((n + 1) * (n + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have hreal : ((n + 1) ^ (n + 1) : ℝ) ≤ (2 : ℝ) ^ (((n + 1) * (n + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  refine hreal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hx : (31 : ℝ) ≤ n + 1 := by
    have : (30 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [higmanExponent]
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n + 1 - 31) (by linarith : (0 : ℝ) ≤ n + 1)]

/-- The abelian piece is proved, so the nonabelian bound with constant `C` gives the upper
bound with constant `C + 1`. -/
theorem powerUpperBound_of_nonabelian {M C : ℕ} (hM : 31 ≤ M) (h : NonabelianPowerBound M C) :
    PowerUpperBound M (C + 1) := by
  intro n hn
  have hsplit := g_eq_abelian_add_nonabelian (2 ^ n)
  have hab : (gWith IsAbelian (2 ^ n) : ℝ) ≤ (n + 1) ^ (n + 1) := by
    exact_mod_cast gWith_abelian_le n
  have habJ := abelian_count_le_higman (n := n) (by omega)
  have hnon := h n hn
  rw [hsplit]
  push_cast
  linarith

end Erdos1160
