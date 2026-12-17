module

public import Erdos1160.NilpotentOddOrderBound

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-power counts for the finite odd-order comparison
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The powers of three whose triangular-presentation count can exceed the
finite odd-order budget. -/
def ternaryPowerBudgetExceptions : Finset ℕ :=
  {17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 32, 34}

/-- The binary exponent of the per-order odd-count budget. -/
noncomputable def oddPrimePowerBudgetExponent (m : ℕ) : ℝ := higmanExponent m - m - 10

/-- The remaining ternary counts need only meet the budget at the first
binary exponent where each count is used. -/
def TernaryPowerCountRemainder : Prop :=
  ∀ e ∈ ternaryPowerBudgetExceptions,
    (g (3 ^ e) : ℝ) < (2 : ℝ) ^ oddPrimePowerBudgetExponent (max 27 (Nat.clog 2 (3 ^ e)))

/-- The per-order comparison needed to sum over the composite odd orders. -/
def OddPrimePowerHigmanBound : Prop :=
  ∀ {p e m : ℕ}, 27 ≤ m → p.Prime → 3 ≤ p → 2 ≤ e → p ^ e ≤ 2 ^ m →
    (g (p ^ e) : ℝ) < (2 : ℝ) ^ oddPrimePowerBudgetExponent m

private theorem oddPrimePowerBudgetExponent_mono {m k : ℕ} (hm : 27 ≤ m) (hmk : m ≤ k) :
    oddPrimePowerBudgetExponent m ≤ oddPrimePowerBudgetExponent k := by
  have hexpand (j : ℕ) : oddPrimePowerBudgetExponent j =
      2 / 27 * ((j : ℝ) - 27) ^ 3 + 50 / 9 * ((j : ℝ) - 27) ^ 2 +
        1235 / 9 * ((j : ℝ) - 27) + 1101 := by
    unfold oddPrimePowerBudgetExponent higmanExponent
    ring
  rw [hexpand m, hexpand k]
  have h₀ : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h₁ : (m : ℝ) - 27 ≤ (k : ℝ) - 27 := sub_le_sub_right (by exact_mod_cast hmk) _
  have h₂ := pow_le_pow_left₀ h₀ h₁ 2
  have h₃ := pow_le_pow_left₀ h₀ h₁ 3
  linarith only [h₁, h₂, h₃]

private theorem prime_pow_le_of_exponent {p e : ℕ} (hp : p.Prime) {B : ℝ}
    (hB : ((e + 1).choose 3 : ℝ) * Real.logb 2 p ≤ B) :
    (g (p ^ e) : ℝ) ≤ (2 : ℝ) ^ B := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (p : ℝ) ^ (e + 1).choose 3 =
      (2 : ℝ) ^ (((e + 1).choose 3 : ℝ) * Real.logb 2 p) := by
    rw [← Real.logb_pow]
    exact (Real.rpow_logb (by norm_num) (by norm_num) (pow_pos hp₀ _)).symm
  calc
    _ ≤ (p : ℝ) ^ (e + 1).choose 3 := by
      exact_mod_cast (PrimePresentation.g_prime_pow_le (p := p) (n := e))
    _ ≤ _ := hpow.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB)

private theorem prime_pow_cubic_exponent_le {p e m : ℕ} {d : ℝ}
    (hp : p.Prime) (hpm : p ^ e ≤ 2 ^ m) (hd : 0 < d)
    (hL : d / 6 ≤ Real.logb 2 (p : ℝ) ^ 2) :
    ((e + 1).choose 3 : ℝ) * Real.logb 2 p ≤ (m : ℝ) ^ 3 / d := by
  let L := Real.logb 2 (p : ℝ)
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hL₀ : 0 ≤ L := Real.logb_nonneg (by norm_num) hp₁
  have heL : (e : ℝ) * L ≤ m := by
    change (e : ℝ) * Real.logb 2 (p : ℝ) ≤ m
    rw [← Real.logb_pow, Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hp₀ _),
      Real.rpow_natCast]
    exact_mod_cast hpm
  have hw : 0 ≤ (e : ℝ) ^ 3 * L := by positivity
  have hq : (e : ℝ) ^ 3 / 6 * L ≤ ((e : ℝ) * L) ^ 3 / d := by
    apply (le_div_iff₀ hd).2
    have hmul := mul_le_mul_of_nonneg_right hL hw
    change d / 6 * ((e : ℝ) ^ 3 * L) ≤ L ^ 2 * ((e : ℝ) ^ 3 * L) at hmul
    linarith only [hmul]
  exact (mul_le_mul_of_nonneg_right (choose_three_le_cube_div e) hL₀).trans
    (hq.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) heL 3) hd.le))

private theorem cubic_div_twenty_four_lt_budget {m : ℕ} (hm : 27 ≤ m) :
    (m : ℝ) ^ 3 / 24 < higmanExponent m - m - 10 := by
  have hx : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h :
      higmanExponent m - m - 10 - (m : ℝ) ^ 3 / 24 =
        7 / 216 * ((m : ℝ) - 27) ^ 3 + 157 / 72 * ((m : ℝ) - 27) ^ 2 +
          3319 / 72 * ((m : ℝ) - 27) + 2247 / 8 := by
    unfold higmanExponent
    ring
  rw [← sub_pos, h]
  positivity

private theorem cubic_div_fifteen_lt_budget {m : ℕ} (hm : 64 ≤ m) :
    (m : ℝ) ^ 3 / 15 < higmanExponent m - m - 10 := by
  have hx : 0 ≤ (m : ℝ) - 64 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h :
      higmanExponent m - m - 10 - (m : ℝ) ^ 3 / 15 =
        1 / 135 * ((m : ℝ) - 64) ^ 3 + 44 / 45 * ((m : ℝ) - 64) ^ 2 +
          1501 / 45 * ((m : ℝ) - 64) + 8044 / 135 := by
    unfold higmanExponent
    ring
  rw [← sub_pos, h]
  positivity

private theorem logb_three_lt : Real.logb 2 3 < 65 / 41 := by
  have hp : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (3 : ℝ) ^ (41 : ℕ)) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem ternary_budget_certificate :
    ∀ (m : Fin 64) (e : Fin 40), 27 ≤ m.val → 3 ^ e.val ≤ 2 ^ m.val →
      e.val ∉ ternaryPowerBudgetExceptions →
      1755 * (e.val + 1).choose 3 + 41 * (12 * m.val ^ 2 + 21 * m.val + 324) <
        82 * m.val ^ 3 := by
  decide +kernel

/-- The prime-power share of the finite odd-order budget needs only the
explicitly listed powers of three. -/
theorem oddPrimePower_lt_higman_of_ternary_remainder {p e m : ℕ}
    (hm : 27 ≤ m) (hp : p.Prime) (hp₃ : 3 ≤ p) (hpm : p ^ e ≤ 2 ^ m)
    (hrem : TernaryPowerCountRemainder) :
    (g (p ^ e) : ℝ) < (2 : ℝ) ^ (higmanExponent m - m - 10) := by
  have hfinish {B : ℝ} (hB : ((e + 1).choose 3 : ℝ) * Real.logb 2 p ≤ B)
      (hgap : B < higmanExponent m - m - 10) :
      (g (p ^ e) : ℝ) < (2 : ℝ) ^ (higmanExponent m - m - 10) :=
    (prime_pow_le_of_exponent hp hB).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgap)
  by_cases hp₄ : 4 ≤ p
  · have hL : (2 : ℝ) ≤ Real.logb 2 p := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have htwo : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [Real.rpow_two]
      rw [htwo]
      exact_mod_cast hp₄
    have hL₂ : (24 : ℝ) / 6 ≤ Real.logb 2 (p : ℝ) ^ 2 := calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
    exact hfinish (prime_pow_cubic_exponent_le hp hpm (by norm_num) hL₂)
      (cubic_div_twenty_four_lt_budget hm)
  have hp_eq : p = 3 := by omega
  subst p
  by_cases hm₆₄ : 64 ≤ m
  · have hL : (84 / 53 : ℝ) ≤ Real.logb 2 3 := oddOrderLogThreeLower_lt_logb.le
    have hL₂ : (15 : ℝ) / 6 ≤ Real.logb 2 3 ^ 2 := calc
      _ ≤ (84 / 53 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
    exact hfinish (prime_pow_cubic_exponent_le hp hpm (by norm_num) hL₂)
      (cubic_div_fifteen_lt_budget hm₆₄)
  by_cases he : e ∈ ternaryPowerBudgetExceptions
  · have hk : max 27 (Nat.clog 2 (3 ^ e)) ≤ m :=
      max_le hm (Nat.clog_le_of_le_pow hpm)
    exact (hrem e he).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (oddPrimePowerBudgetExponent_mono (le_max_left _ _) hk))
  have hm' : m < 64 := by omega
  have he' : e < 40 := by
    by_contra! he'
    have h₂ : (2 : ℕ) ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have h₃ : (3 : ℕ) ^ 40 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he'
    exact (by decide : ¬ (3 : ℕ) ^ 40 ≤ 2 ^ 63) (h₃.trans (hpm.trans h₂))
  have hcert := ternary_budget_certificate ⟨m, hm'⟩ ⟨e, he'⟩ hm hpm he
  have hcert' : (1755 : ℝ) * ((e + 1).choose 3 : ℝ) +
      41 * (12 * (m : ℝ) ^ 2 + 21 * m + 324) < 82 * (m : ℝ) ^ 3 := by
    exact_mod_cast hcert
  have hgap : ((e + 1).choose 3 : ℝ) * (65 / 41) < higmanExponent m - m - 10 := by
    unfold higmanExponent
    linarith only [hcert']
  exact hfinish (mul_le_mul_of_nonneg_left logb_three_lt.le (by positivity)) hgap

/-- The finite checks remove all other prime powers from the per-order budget. -/
theorem oddPrimePowerHigmanBound_of_ternary_remainder (hrem : TernaryPowerCountRemainder) :
    OddPrimePowerHigmanBound :=
  fun hm hp hp₃ _ hpm => oddPrimePower_lt_higman_of_ternary_remainder hm hp hp₃ hpm hrem

end Erdos1160

/-- info: 'Erdos1160.oddPrimePower_lt_higman_of_ternary_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPrimePower_lt_higman_of_ternary_remainder
