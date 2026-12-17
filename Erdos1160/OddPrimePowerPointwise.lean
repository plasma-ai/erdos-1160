module

public import Erdos1160.TernaryRankPresentationCount
import all Erdos1160.FinitePrimePowerRemainder
import Erdos1160.HigmanBound
import Erdos1160.TernaryCenterRecurrence

/-!
# The pointwise comparison for odd prime powers

The triangular presentation bound handles primes at least five. For ternary
powers below the general odd-order threshold, rank-specific presentations and
the existing center-count recurrence give enough room in Higman's lower bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem cubic_div_twenty_four_le_higman {m : ℕ} (hm : 16 ≤ m) :
    (m : ℝ) ^ 3 / 24 ≤ higmanExponent m := by
  have hx : 0 ≤ (m : ℝ) - 16 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h :
      higmanExponent m - (m : ℝ) ^ 3 / 24 =
        7 / 216 * ((m : ℝ) - 16) ^ 3 + 10 / 9 * ((m : ℝ) - 16) ^ 2 +
          98 / 9 * ((m : ℝ) - 16) + 554 / 27 := by
    unfold higmanExponent
    ring
  rw [← sub_nonneg, h]
  positivity

private theorem g_prime_pow_le_g_two_pow_of_five_le {p e m : ℕ}
    (hp : p.Prime) (hp₅ : 5 ≤ p) (hpm : p ^ e ≤ 2 ^ m) (hm : 16 ≤ m) :
    g (p ^ e) ≤ g (2 ^ m) := by
  have hL : (2 : ℝ) ≤ Real.logb 2 p := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
    norm_num
    exact_mod_cast (show 4 ≤ p by omega)
  have hL₂ : (24 : ℝ) / 6 ≤ Real.logb 2 (p : ℝ) ^ 2 := calc
    _ = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
  have h := (prime_pow_cubic_exponent_le hp hpm (by norm_num) hL₂).trans
    (cubic_div_twenty_four_le_higman hm)
  exact_mod_cast (prime_pow_le_of_exponent hp h).trans (higman_lower_bound (by omega))

private def ternaryCountCap (e : ℕ) : ℕ :=
  if e = 9 then 2 ^ 135 else if e = 10 then 2 ^ 194 else if e = 11 then 2 ^ 269 else
    ∑ d ∈ range (e + 1),
      3 ^ ((e - d) * (d + 1).choose 2 + (d + 1) * (e - d).choose 2)

private theorem g_three_pow_le_ternaryCountCap (e : ℕ) : g (3 ^ e) ≤ ternaryCountCap e := by
  obtain ⟨h₉, h₁₀, h₁₁⟩ := TernaryCenter.finite_pure_ternary_bounds
  unfold ternaryCountCap
  split
  · next he => rw [he]; exact h₉
  split
  · next he => rw [he]; exact h₁₀
  split
  · next he => rw [he]; exact h₁₁
  · exact g_three_pow_le_rank_sum e

/-- At exponent sixteen the exact linear group orders give a sharper lower bound. -/
private def ternaryDyadicExponent (m : ℕ) : ℕ :=
  if m = 16 then 194 else (2 * m ^ 3 + 6 * m - (12 * m ^ 2 + 54)) / 27

private theorem two_pow_ternaryDyadicExponent_le {m : ℕ} (hm : 16 ≤ m) :
    2 ^ ternaryDyadicExponent m ≤ g (2 ^ m) := by
  unfold ternaryDyadicExponent
  split
  · next he =>
      rw [he]
      exact (two_pow_lt_g_of_count 10 6 194 (by decide +kernel)).le
  let a := 2 * m ^ 3 + 6 * m
  let b := 12 * m ^ 2 + 54
  have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hbaR : 12 * (m : ℝ) ^ 2 + 54 ≤ 2 * (m : ℝ) ^ 3 + 6 * m := by
    nlinarith only [hmR, mul_nonneg (sub_nonneg.mpr hmR) (sq_nonneg (m : ℝ))]
  have hba : b ≤ a := by exact_mod_cast hbaR
  have hdiv : (a - b) / 27 * 27 ≤ a - b := Nat.div_mul_le_self _ _
  have hdivR : (((a - b) / 27 : ℕ) : ℝ) * 27 ≤ (a : ℝ) - b := by
    rw [← Nat.cast_sub hba]
    exact_mod_cast hdiv
  have hpow : (((a - b) / 27 : ℕ) : ℝ) ≤ higmanExponent m := by
    unfold higmanExponent
    simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hdivR
    linarith only [hdivR]
  have hreal := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow).trans
    (higman_lower_bound (by omega : 7 ≤ m))
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem ternary_pointwise_certificate :
    ∀ (m : Fin 27) (e : Fin 17), 16 ≤ m.val → 3 ^ e.val ≤ 2 ^ m.val →
      ternaryCountCap e.val ≤ 2 ^ ternaryDyadicExponent m.val := by
  decide +kernel

private theorem g_three_pow_le_g_two_pow {e m : ℕ} (hem : 3 ^ e ≤ 2 ^ m) (hm : 16 ≤ m) :
    g (3 ^ e) ≤ g (2 ^ m) := by
  by_cases hm₂₇ : 27 ≤ m
  · have h := oddPrimePower_lt_higman_of_ternary_remainder hm₂₇ Nat.prime_three le_rfl hem
      ternaryPowerCountRemainder_proved
    have hgap : higmanExponent m - m - 10 ≤ higmanExponent m := by
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast h.le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap).trans
      (higman_lower_bound (by omega : 7 ≤ m)))
  have hm' : m < 27 := by omega
  have he' : e < 17 := by
    by_contra! he
    have h₃ : (3 : ℕ) ^ 17 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
    have h₂ : (2 : ℕ) ^ m ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : ¬ (3 : ℕ) ^ 17 ≤ 2 ^ 26) (h₃.trans (hem.trans h₂))
  exact (g_three_pow_le_ternaryCountCap e).trans
    ((ternary_pointwise_certificate ⟨m, hm'⟩ ⟨e, he'⟩ hm hem).trans
      (two_pow_ternaryDyadicExponent_le hm))

/-- Every odd prime power up to `2^m` satisfies the pointwise comparison for `m ≥ 16`. -/
theorem g_odd_prime_pow_le_g_two_pow {p e m : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hpm : p ^ e ≤ 2 ^ m) (hm : 16 ≤ m) : g (p ^ e) ≤ g (2 ^ m) := by
  by_cases hp₅ : 5 ≤ p
  · exact g_prime_pow_le_g_two_pow_of_five_le hp hp₅ hpm hm
  have hp_ne : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hp
  have hp_eq : p = 3 := by omega
  subst p
  exact g_three_pow_le_g_two_pow hpm hm

end Erdos1160

/-- info: 'Erdos1160.g_odd_prime_pow_le_g_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_prime_pow_le_g_two_pow
