module

public import Erdos1160.ChiefFactorWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import all Erdos1160.NilpotentOddOrderBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic bounds for the chief-factor envelope

The triangular relation weights split into their binary and odd parts.
The logarithm of the remaining factor is controlled by prime multiplicity.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem three_le_of_mem_odd_primeFactors {q p : ℕ} (hq : Odd q) (hp : p ∈ q.primeFactors) :
    3 ≤ p := by
  have hp2 : p ≠ 2 := fun h => hq.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

private theorem logb_eq_sum_prime_mass (q : ℕ) :
    Real.logb 2 q = ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * Real.logb 2 p := by
  rw [Real.logb_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem primeFactorsList_length_le_odd_log {q : ℕ} (hq : Odd q) :
    (q.primeFactorsList.length : ℝ) ≤ 2 / 3 * Real.logb 2 q := by
  have hlen : (∑ p ∈ q.primeFactors, q.factorization p) = q.primeFactorsList.length := by
    simp only [← Nat.primeFactorsList_count_eq]
    simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card, Nat.toFinset_factors] using
      Multiset.toFinset_sum_count_eq (q.primeFactorsList : Multiset ℕ)
  have hsum : (q.primeFactorsList.length : ℝ) * (3 / 2) ≤ Real.logb 2 q := by
    rw [← hlen, Nat.cast_sum, Finset.sum_mul, logb_eq_sum_prime_mass]
    apply Finset.sum_le_sum
    intro p hp
    have hL : (3 / 2 : ℝ) ≤ Real.logb 2 p := by
      calc
        _ ≤ oddOrderLogThreeLower := by norm_num [oddOrderLogThreeLower]
        _ ≤ Real.logb 2 3 := oddOrderLogThreeLower_lt_logb.le
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast three_le_of_mem_odd_primeFactors hq hp)
    exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
  linarith only [hsum]

private theorem chiefFactorWeight_pos (n : ℕ) : 0 < chiefFactorWeight n := by
  unfold chiefFactorWeight
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- The chief-factor envelope is positive at every positive order. -/
theorem chiefFactorEnvelope_pos {n : ℕ} (hn : 0 < n) : 0 < chiefFactorEnvelope n :=
  Nat.mul_pos (pow_pos hn _) (chiefFactorWeight_pos n)

private theorem chiefFactorWeight_log_le_of_odd {q : ℕ} (hq : Odd q) :
    Real.logb 2 (chiefFactorWeight q) ≤ (Real.logb 2 q) ^ 3 / 15 := by
  let t (p : ℕ) : ℝ := (q.factorization p : ℝ) * Real.logb 2 p
  let S := q.primeFactors
  let b := ∑ p ∈ S, t p
  have ht (p : ℕ) (hp : p ∈ S) : 0 ≤ t p := by
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hp1)
  have hf (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < (p : ℝ) ^ (q.factorization p + 1).choose 3 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact pow_pos hp0 _
  have hb : Real.logb 2 q = b := logb_eq_sum_prime_mass q
  simp only [chiefFactorWeight, Nat.cast_prod, Nat.cast_pow]
  change Real.logb 2 (∏ p ∈ S, (p : ℝ) ^ (q.factorization p + 1).choose 3) ≤ _
  rw [Real.logb_prod _ _ (fun p hp => (hf p hp).ne'), hb]
  calc
    _ ≤ ∑ p ∈ S, t p ^ 3 / 15 := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [t, Real.logb_pow] using
        choose_mul_logb_le_cube_div p (q.factorization p) (three_le_of_mem_odd_primeFactors hq hp)
    _ ≤ ∑ p ∈ S, b ^ 2 * t p / 15 := by
      apply Finset.sum_le_sum
      intro p hp
      have hle : t p ≤ b := Finset.single_le_sum ht hp
      have hpow := pow_le_pow_left₀ (ht p hp) hle 2
      have hmul := mul_le_mul_of_nonneg_right hpow (ht p hp)
      nlinarith only [hmul]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [b]
      ring

private theorem chiefFactorWeight_two_pow_mul {a q : ℕ} (hq : Odd q) :
    chiefFactorWeight (2 ^ a * q) = 2 ^ (a + 1).choose 3 * chiefFactorWeight q := by
  classical
  by_cases ha : a = 0
  · subst a
    simp [Nat.choose]
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hS : (2 ^ a * q).primeFactors = insert 2 q.primeFactors := by
    rw [Nat.primeFactors_mul hpow hq0, Nat.primeFactors_prime_pow ha Nat.prime_two]
    simp
  have h2 : 2 ∉ q.primeFactors := fun hp => hq.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hF2 : (2 ^ a * q).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hq0, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  calc
    _ = 2 ^ (a + 1).choose 3 * ∏ p ∈ q.primeFactors, p ^ ((2 ^ a * q).factorization p + 1).choose 3 := by
      rw [chiefFactorWeight, hS, Finset.prod_insert h2, hF2]
    _ = _ := by
      unfold chiefFactorWeight
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hz : ((2 : ℕ) ^ a).factorization p = 0 := by
        rw [Nat.prime_two.factorization_pow, Finsupp.single_apply]
        simp [Ne.symm hp2]
      rw [Nat.factorization_mul hpow hq0, Finsupp.add_apply, hz, zero_add]

private theorem logb_two_pow_mul (a q : ℕ) (hq : q ≠ 0) :
    Real.logb 2 ((2 ^ a * q : ℕ) : ℝ) = (a : ℝ) + Real.logb 2 q := by
  push_cast
  rw [Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr hq), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- The chief-factor envelope has separate cubic bounds in the binary exponent
and odd logarithm, and a quadratic bound for the multiplicity factor. -/
theorem chiefFactorEnvelope_log_le {a q : ℕ} (hq : Odd q) :
    Real.logb 2 (chiefFactorEnvelope (2 ^ a * q)) ≤
      (a : ℝ) ^ 3 / 6 + (Real.logb 2 q) ^ 3 / 15 +
        2 * ((a : ℝ) + 2 / 3 * Real.logb 2 q) * ((a : ℝ) + Real.logb 2 q) := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hlogq : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1
  have hn : (0 : ℝ) < ((2 ^ a * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) (Nat.pos_of_ne_zero hq0)
  have hw : (0 : ℝ) < (chiefFactorWeight (2 ^ a * q) : ℝ) := by
    exact_mod_cast chiefFactorWeight_pos (2 ^ a * q)
  have hwo : (0 : ℝ) < (chiefFactorWeight q : ℝ) := by exact_mod_cast chiefFactorWeight_pos q
  have hlen := (Nat.perm_primeFactorsList_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hq0).length_eq
  rw [Nat.prime_two.primeFactorsList_pow, List.length_append, List.length_replicate] at hlen
  have hmult : ((2 ^ a * q : ℕ).primeFactorsList.length : ℝ) ≤ (a : ℝ) + 2 / 3 * Real.logb 2 q := by
    rw [hlen, Nat.cast_add]
    exact add_le_add (le_refl _) (primeFactorsList_length_le_odd_log hq)
  have hcoefficient := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmult (show 0 ≤ (2 : ℝ) by norm_num))
    (show 0 ≤ (a : ℝ) + Real.logb 2 q by positivity)
  have hlogw : Real.logb 2 (chiefFactorWeight (2 ^ a * q)) =
      ((a + 1).choose 3 : ℝ) + Real.logb 2 (chiefFactorWeight q) := by
    rw [chiefFactorWeight_two_pow_mul hq]
    push_cast
    rw [Real.logb_mul (by positivity) hwo.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  rw [chiefFactorEnvelope, Nat.cast_mul, Nat.cast_pow,
    Real.logb_mul (pow_ne_zero _ hn.ne') hw.ne', Real.logb_pow, logb_two_pow_mul a q hq0, hlogw]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hcoefficient, choose_three_le_cube_div a, chiefFactorWeight_log_le_of_odd hq]

/-- The cutoff bounds the odd logarithm by the remaining dyadic exponent. -/
theorem chiefFactorEnvelope_log_le_of_lt_two_pow {a q m : ℕ} (hq : Odd q) (hm : 2 ^ a * q < 2 ^ m) :
    Real.logb 2 (chiefFactorEnvelope (2 ^ a * q)) ≤
      (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 / 3 * (m : ℝ) ^ 2 + 2 / 3 * (a : ℝ) * m := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hlogq : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1
  have hn : (0 : ℝ) < ((2 ^ a * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) (Nat.pos_of_ne_zero hq0)
  have hlog : (a : ℝ) + Real.logb 2 q ≤ m := by
    rw [← logb_two_pow_mul a q hq0]
    calc
      _ ≤ Real.logb 2 ((2 ^ m : ℕ) : ℝ) := (Real.logb_lt_logb (by norm_num) hn (by exact_mod_cast hm)).le
      _ = _ := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hx : Real.logb 2 q ≤ (m : ℝ) - a := le_sub_iff_add_le.mpr (by linarith only [hlog])
  have hcube := pow_le_pow_left₀ hlogq hx 3
  have hca : 2 * ((a : ℝ) + 2 / 3 * Real.logb 2 q) ≤ 2 * ((a : ℝ) + 2 / 3 * ((m : ℝ) - a)) := by
    linarith only [hx]
  have hcn : 0 ≤ 2 * ((a : ℝ) + 2 / 3 * ((m : ℝ) - a)) :=
    (show 0 ≤ 2 * ((a : ℝ) + 2 / 3 * Real.logb 2 q) by positivity).trans hca
  have hcost := mul_le_mul hca hlog (show 0 ≤ (a : ℝ) + Real.logb 2 q by positivity) hcn
  exact (chiefFactorEnvelope_log_le hq).trans (by nlinarith only [hcube, hcost])

end Erdos1160

/-- info: 'Erdos1160.chiefFactorEnvelope_log_le_of_lt_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelope_log_le_of_lt_two_pow
