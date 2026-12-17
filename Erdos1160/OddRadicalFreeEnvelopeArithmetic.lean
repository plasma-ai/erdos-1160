module

public import Erdos1160.OddRadicalFreeEnvelope

import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.OddOrderRecurrence

/-!
# The radical-free odd-order allowance above forty binary digits
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem oddOrderMassEnvelope_lower {n : ℕ} (hn : n ≠ 0) :
    (625 / 20184 : ℝ) * (Real.logb 2 n) ^ 3 + 3 / 2 * Real.logb 2 n ≤
      oddOrderMassEnvelope n := by
  rw [← oddOrderThreeMass_add_oddOrderOtherMass hn]
  let U := oddOrderThreeMass n
  let V := oddOrderOtherMass n
  have hU : 0 ≤ U := oddOrderThreeMass_nonneg n
  change _ * (U + V) ^ 3 + _ * (U + V) ≤ oddOrderEnvelope U V
  unfold oddOrderEnvelope oddOrderLogThreeLower oddOrderLogFiveLower
  norm_num1
  nlinarith only [mul_nonneg hU (sq_nonneg (U - 4 * V)), pow_nonneg hU 3]

private theorem odd_prime_multiplicity_mul_lower_le_log {n : ℕ} (ho : Odd n) :
    (n.primeFactorsList.length : ℝ) * (84 / 53) ≤ Real.logb 2 n := by
  have hlen : (∑ p ∈ n.primeFactors, n.factorization p) = n.primeFactorsList.length := by
    simp only [← Nat.primeFactorsList_count_eq]
    simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card, Nat.toFinset_factors] using
      Multiset.toFinset_sum_count_eq (n.primeFactorsList : Multiset ℕ)
  rw [← hlen, Nat.cast_sum, Finset.sum_mul, logb_eq_sum_prime_mass]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact oddOrderLogThreeLower_lt_logb.le.trans
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast three_le_of_mem_odd_primeFactors ho hp))

/-- The polynomial census of radical-free classes fits the odd terminal
allowance at every odd order at least two to the fortieth power. -/
theorem odd_radical_free_polynomial_le_envelope {n : ℕ} (ho : Odd n) (hn : 2 ^ 40 ≤ n) :
    ((n ^ (2 * n.primeFactorsList.length) : ℕ) : ℝ) ≤
      (1 / 1600 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn
  let x := Real.logb 2 n
  have hx : 40 ≤ x := by
    have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (40 : ℕ)) (by exact_mod_cast hn : (2 : ℝ) ^ (40 : ℕ) ≤ n)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact h
  have hx0 : 0 ≤ x - 40 := sub_nonneg.mpr hx
  have hcubic : 11 + (53 / 42 : ℝ) * x ^ 2 ≤ (625 / 20184 : ℝ) * x ^ 3 + 3 / 2 * x := by
    nlinarith only [hx0, sq_nonneg (x - 40), pow_nonneg hx0 3]
  have hlength := odd_prime_multiplicity_mul_lower_le_log ho
  change _ ≤ x at hlength
  have hmass : 2 * (n.primeFactorsList.length : ℝ) * x ≤ (53 / 42 : ℝ) * x ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlength (by linarith only [hx] : 0 ≤ x)]
  have hexp : 11 + Real.logb 2 ((n : ℝ) ^ (2 * n.primeFactorsList.length)) ≤ oddOrderMassEnvelope n := by
    rw [Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact (add_le_add_right hmass 11).trans (hcubic.trans (oddOrderMassEnvelope_lower hn0.ne'))
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hexp
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
  norm_num at hpow
  rw [Nat.cast_pow]
  linarith only [hpow, (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * n.primeFactorsList.length) by positivity)]

/-- The polynomial radical-free census leaves a separate terminal allowance
only below the smaller of the finite cutoff and two to the fortieth power. -/
theorem finiteNonsolvableOddCountBound_of_polynomial_and_small_radical_free {T : ℕ}
    (hlarge : ∀ n : ℕ, 2 ^ 40 ≤ n → n < 2 ^ T → Odd n → ¬ OddOrderSolvabilityCriterion n →
      gWith (fun G => solvableRadical G = ⊥) n ≤ n ^ (2 * n.primeFactorsList.length))
    (hsmall : ∀ n : ℕ, 1 < n → n < 2 ^ 40 → n < 2 ^ T → Odd n → ¬ OddOrderSolvabilityCriterion n →
      (gWith (fun G => solvableRadical G = ⊥) n : ℝ) ≤
        (1 / 1600 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n) :
    FiniteNonsolvableOddCountBound T := by
  apply finiteNonsolvableOddCountBound_of_radical_free
  intro n hn hnT ho hs
  by_cases hlarge' : 2 ^ 40 ≤ n
  · exact (by exact_mod_cast hlarge n hlarge' hnT ho hs :
      (gWith (fun G => solvableRadical G = ⊥) n : ℝ) ≤ ((n ^ (2 * n.primeFactorsList.length) : ℕ) : ℝ)).trans
        (odd_radical_free_polynomial_le_envelope ho hlarge')
  · exact hsmall n hn (lt_of_not_ge hlarge') hnT ho hs

end Erdos1160

/-- info: 'Erdos1160.finiteNonsolvableOddCountBound_of_polynomial_and_small_radical_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteNonsolvableOddCountBound_of_polynomial_and_small_radical_free
