module

public import Erdos1160.HigmanCount
public import Erdos1160.Hypotheses

/-!
# The Higman lower bound `g(2^n) ≥ 2^J(n)`

Write `n = d + k` with `d` close to `2n/3`: `d = 2t + 1, k = t + 2` when `n = 3t + 3`,
`d = 2t, k = t + 1` when `n = 3t + 1`, and `d = 2t + 1, k = t + 1` when `n = 3t + 2`.
Higman's count gives `g(2^n) ≥ 2^(kD - 1 - d² - k²)` with `D = d(d+1)/2`, and in each case
this exponent exceeds `J(n) = 2n³/27 - 4n²/9 + 2n/9 - 2` by a nonnegative amount that is
linear in `t`. The bound holds for every `n ≥ 7`.
-/

@[expose] public section

namespace Erdos1160

open Higman

/-- If `k + 1 ≤ D`, then `2^(kD) ≤ 2 * 2^(d²) * 2^(k²) * g(2^(d+k))`. -/
theorem two_pow_le_g_of_count {d k : ℕ} (hk : 1 ≤ k) (hD : k + 1 ≤ d * (d + 1) / 2) :
    2 ^ (k * (d * (d + 1) / 2)) ≤ 2 * (2 ^ (d * d) * 2 ^ (k * k) * g (2 ^ (d + k))) := by
  have hcount := higman_count d k
  have hsmall : 2 * (2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2))) ≤
      2 ^ (k * (d * (d + 1) / 2)) := by
    rw [← mul_assoc, ← pow_succ', ← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : (k - 1) * (d * (d + 1) / 2) + d * (d + 1) / 2 = k * (d * (d + 1) / 2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    omega
  generalize 2 ^ (k * (d * (d + 1) / 2)) = P at hcount hsmall ⊢
  generalize 2 ^ (d * d) * 2 ^ (k * k) * g (2 ^ (d + k)) = A at hcount ⊢
  generalize 2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2)) = Q at hcount hsmall
  omega

/-- A fixed-dimension Higman lower bound: if `|GL(d)| |GL(k)| 2^c` plus the non-spanning count
is below `2^(kD)`, then `g(2^(d+k)) > 2^c`. -/
theorem two_pow_lt_g_of_count (d k c : ℕ)
    (h : glCard d * glCard k * 2 ^ c + 2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2)) <
      2 ^ (k * (d * (d + 1) / 2))) : 2 ^ c < g (2 ^ (d + k)) := by
  by_contra hg
  have hle := Nat.mul_le_mul_left (glCard d * glCard k) (not_lt.1 hg)
  have := higman_count_exact d k
  omega

/-- The exponent comparison behind the Higman bound, for `n = d + k`. -/
theorem higman_exponent_le {n d k D : ℕ} (hn : n = d + k) (hDd : D * 2 = d * (d + 1))
    (h : higmanExponent n ≤ k * D - 1 - d * d - k * k) (hk : 1 ≤ k) (hD : k + 1 ≤ D) :
    (2 : ℝ) ^ higmanExponent n ≤ g (2 ^ n) := by
  have hDdef : d * (d + 1) / 2 = D := by omega
  have hnat := two_pow_le_g_of_count hk (hDdef ▸ hD)
  rw [hDdef, ← hn] at hnat
  have hreal : (2 : ℝ) ^ (k * D) ≤ 2 * (2 ^ (d * d) * 2 ^ (k * k) * g (2 ^ n)) := by
    exact_mod_cast hnat
  have hexp : ((k * D : ℕ) : ℝ) - ((1 + d * d + k * k : ℕ) : ℝ) = k * D - 1 - d * d - k * k := by
    push_cast
    ring
  have hpos : (0 : ℝ) < 2 ^ (1 + d * d + k * k) := by positivity
  calc (2 : ℝ) ^ higmanExponent n
      ≤ (2 : ℝ) ^ ((k * D : ℝ) - 1 - d * d - k * k) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = (2 : ℝ) ^ (k * D) / 2 ^ (1 + d * d + k * k) := by
        rw [← hexp, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ g (2 ^ n) := by
        rw [div_le_iff₀ hpos, pow_add, pow_add, pow_one]
        nlinarith [hreal]

/-- **Higman's lower bound.** `g(2^n) ≥ 2^J(n)` for every `n ≥ 7`. -/
theorem higman_lower_bound {n : ℕ} (hn : 7 ≤ n) : (2 : ℝ) ^ higmanExponent n ≤ g (2 ^ n) := by
  obtain ⟨t, ht | ht | ht⟩ : ∃ t, n = 3 * t + 3 ∨ n = 3 * t + 1 ∨ n = 3 * t + 2 :=
    ⟨(n - 1) / 3, by omega⟩
  · have ht2 : 2 ≤ t := by omega
    refine higman_exponent_le (d := 2 * t + 1) (k := t + 2) (D := (2 * t + 1) * (t + 1))
      (by omega) (by ring) ?_ (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith
  · have ht2 : 2 ≤ t := by omega
    refine higman_exponent_le (d := 2 * t) (k := t + 1) (D := t * (2 * t + 1))
      (by omega) (by ring) ?_ (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith
  · have ht2 : 2 ≤ t := by omega
    refine higman_exponent_le (d := 2 * t + 1) (k := t + 1) (D := (2 * t + 1) * (t + 1))
      (by omega) (by ring) ?_ (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith

/-- The Higman lower bound holds from every cutoff `M ≥ 7`. -/
theorem higmanLowerBound {M : ℕ} (hM : 7 ≤ M) : HigmanLowerBound M :=
  fun _ hn => higman_lower_bound (hM.trans hn)

end Erdos1160
