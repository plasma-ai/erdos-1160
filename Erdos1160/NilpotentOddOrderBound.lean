module

public import Erdos1160.NilpotentProductCount
public import Erdos1160.OddOrderPolynomial
public import Erdos1160.PrimeGroupCode

/-!
# A logarithmic bound for finite nilpotent groups of odd order

The cubic costs of the Sylow factors add. Each prime factor is at least
three, and a sum of cubes of nonnegative numbers is at most the cube of
their sum.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The triangular presentation exponent is at most one sixth of the cube. -/
theorem choose_three_le_cube_div (e : ℕ) :
    ((e + 1).choose 3 : ℝ) ≤ (e : ℝ) ^ 3 / 6 := by
  cases e with
  | zero => norm_num [Nat.choose]
  | succ e =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (e + 2) 3
    have hNat : e * (e + 1) * (e + 2) = 6 * (e + 2).choose 3 := by
      simpa only [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ,
        Nat.descFactorial_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_right, Nat.sub_zero,
        mul_one, ← mul_assoc, show e + 2 - 1 = e + 1 by omega] using h
    have hR : (e : ℝ) * (e + 1) * (e + 2) = 6 * ((e + 2).choose 3 : ℝ) := by
      exact_mod_cast hNat
    push_cast
    nlinarith only [hR, show 0 ≤ (e : ℝ) by positivity]

private theorem choose_mul_logb_le_cube_div (p e : ℕ) (hp : 3 ≤ p) :
    ((e + 1).choose 3 : ℝ) * Real.logb 2 p ≤ ((e : ℝ) * Real.logb 2 p) ^ 3 / 15 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  let L := Real.logb 2 (p : ℝ)
  have hL : (84 / 53 : ℝ) ≤ L := by
    exact oddOrderLogThreeLower_lt_logb.le.trans
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hpR)
  have hL₀ : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 84 / 53).trans hL
  have hL₂ : 5 / 2 ≤ L ^ 2 := by
    calc
      _ ≤ (84 / 53 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
  calc
    _ ≤ (e : ℝ) ^ 3 / 6 * L := mul_le_mul_of_nonneg_right (choose_three_le_cube_div e) hL₀
    _ ≤ _ := by
      change (e : ℝ) ^ 3 / 6 * L ≤ ((e : ℝ) * L) ^ 3 / 15
      nlinarith only [mul_nonneg (show 0 ≤ (e : ℝ) ^ 3 * L by positivity)
        (sub_nonneg.mpr hL₂)]

/-- The product of the Sylow group counts at an odd order is bounded by a cubic
in the base-two logarithm of the order. -/
theorem odd_sylow_product_le_log_cubic {b : ℕ} (hb : Odd b) :
    ((∏ p ∈ b.primeFactors, g (p ^ b.factorization p) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) := by
  have hb₀ : 0 < b := by obtain ⟨c, hc⟩ := hb; omega
  let S := b.primeFactors
  let f (p : ℕ) : ℝ := (p : ℝ) ^ (b.factorization p + 1).choose 3
  let t (p : ℕ) : ℝ := (b.factorization p : ℝ) * Real.logb 2 p
  have hpge (p : ℕ) (hp : p ∈ S) : 3 ≤ p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp₂ : p ≠ 2 := fun h => hb.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    omega
  have hp₀ (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) := by
    exact_mod_cast (show 0 < p from (by decide : 0 < 3).trans_le (hpge p hp))
  have ht₀ (p : ℕ) (hp : p ∈ S) : 0 ≤ t p := by
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from (by decide : 1 ≤ 3).trans (hpge p hp))
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hp₁)
  have hprod : (∏ p ∈ S, (p : ℝ) ^ b.factorization p) = (b : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hb₀.ne').symm
  have hsum : ∑ p ∈ S, t p = Real.logb 2 b := by
    rw [← hprod, Real.logb_prod _ _ (fun p hp => pow_ne_zero _ (hp₀ p hp).ne')]
    simp only [t, Real.logb_pow]
  have hcube : ∑ p ∈ S, t p ^ 3 / 15 ≤ (∑ p ∈ S, t p) ^ 3 / 15 := by
    let u := ∑ p ∈ S, t p
    calc
      _ ≤ ∑ p ∈ S, u ^ 2 * t p / 15 := by
        apply Finset.sum_le_sum
        intro p hp
        have hle : t p ≤ u := Finset.single_le_sum ht₀ hp
        have hpow : t p ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (ht₀ p hp) hle 2
        have hmul := mul_le_mul_of_nonneg_right hpow (ht₀ p hp)
        nlinarith only [hmul]
      _ = _ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        dsimp [u]
        ring
  have hf₀ (p : ℕ) (hp : p ∈ S) : 0 < f p := pow_pos (hp₀ p hp) _
  have hpos : 0 < ∏ p ∈ S, f p := Finset.prod_pos hf₀
  have hlog : Real.logb 2 (∏ p ∈ S, f p) ≤ (Real.logb 2 b) ^ 3 / 15 := by
    rw [Real.logb_prod _ _ (fun p hp => (hf₀ p hp).ne'), ← hsum]
    refine (Finset.sum_le_sum fun p hp => ?_).trans hcube
    simpa only [f, t, Real.logb_pow] using choose_mul_logb_le_cube_div p _ (hpge p hp)
  have hnat : (∏ p ∈ S, g (p ^ b.factorization p)) ≤
      ∏ p ∈ S, p ^ (b.factorization p + 1).choose 3 := by
    apply Finset.prod_le_prod
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact PrimePresentation.g_prime_pow_le
  calc
    _ ≤ ∏ p ∈ S, f p := by
      dsimp [S, f]
      exact_mod_cast hnat
    _ = (2 : ℝ) ^ Real.logb 2 (∏ p ∈ S, f p) := (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog

/-- The number of finite nilpotent groups of odd order is bounded by a cubic
in the base-two logarithm of the order. -/
theorem gWith_nilpotent_le_log_cubic {b : ℕ} (hb : Odd b) :
    (gWith (fun G => Group.IsNilpotent G) b : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) := by
  exact (Nat.cast_le.mpr (gWith_nilpotent_le_sylow_product b)).trans (odd_sylow_product_le_log_cubic hb)

end Erdos1160

/-- info: 'Erdos1160.gWith_nilpotent_le_log_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nilpotent_le_log_cubic
