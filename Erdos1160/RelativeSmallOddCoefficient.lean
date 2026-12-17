module

public import Erdos1160.RelativeBinaryCoreCount
public import Erdos1160.RelativeSmallOddArithmetic
import all Erdos1160.OddPrimeActionBudget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative core coefficient for small odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The coefficient of the Sylow two group count fits the Higman increment
with an allowance of two bits per binary exponent of the cutoff. -/
theorem relative_small_odd_coefficient_le {a q m : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2) (hqa : 3 * q ≤ a) (hm : 2 ^ a * q < 2 ^ m) :
    ((∑ u ∈ range (min a q + 1), q.factorial ^ (u + q.primeFactorsList.length) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
  let s := q.log2
  let t := m - (a + 1)
  let B := higmanExponent m - higmanExponent (a + 1) - 2 * m - a
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hqpow : 2 ^ s ≤ q := Nat.log2_self_le hq0
  have hstep : a + s < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hqpow).trans_lt hm
  have hmt : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hst : s ≤ t := by omega
  have hgap := higmanExponent_add_relative_gap_ge a t (by omega : 5 ≤ t)
  rw [hmt] at hgap
  have hlarge : ∀ j : ℕ, 12 ≤ j → 128 * (j + 1) ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have hsq : 128 * (s + 1) ≤ q := (hlarge s (by omega)).trans hqpow
  have ha : 8192 ≤ a := by
    have hqmin : 4096 ≤ q :=
      (Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 12 ≤ s by omega)).trans hqpow
    omega
  have hlen : q.primeFactorsList.length ≤ s := by
    apply (Nat.le_log2 hq0).mpr
    exact (two_pow_length_le_prod q.primeFactorsList
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hq0)
  have hfact : q.factorial ≤ 2 ^ (q * (s + 1)) := by
    refine (Nat.factorial_le_pow q).trans ?_
    rw [mul_comm q, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := q)).le _
  have hterms (u : ℕ) (hu : u ∈ range (min a q + 1)) :
      ((q.factorial ^ (u + q.primeFactorsList.length) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ B := by
    have hmin : u ≤ min a q := Nat.le_of_lt_succ (mem_range.mp hu)
    have hua : u ≤ a := hmin.trans (min_le_left _ _)
    have huq : u ≤ q := hmin.trans (min_le_right _ _)
    let z := q * (s + 1) * (u + q.primeFactorsList.length) +
      (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
    have hterm : q.factorial ^ (u + q.primeFactorsList.length) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) ≤ 2 ^ z := by
      dsimp [z]
      rw [pow_add (2 : ℕ) (q * (s + 1) * (u + q.primeFactorsList.length)),
        pow_mul (2 : ℕ) (q * (s + 1))]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfact _)
    have hweight : ((u : ℝ) + q.primeFactorsList.length) * q * (s + 1) ≤ (u + s + 1) * q * (s + 1) := by
      have hsum : (u : ℝ) + q.primeFactorsList.length ≤ u + s + 1 := by
        have hlen' : (q.primeFactorsList.length : ℝ) ≤ s := by exact_mod_cast hlen
        linarith only [hlen']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity)) (by positivity)
    have haction : ((a : ℝ) - u) ^ 2 * q.primeFactors.card +
        2 * ((a : ℝ) - u) * q.primeFactorsList.length ≤ ((a : ℝ) - u) ^ 2 * s / 5 + 2 * a * s := by
      have hnat := odd_prime_action_exponent_le (r := a - u) hq hs
      have hreal : ((5 * ((a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
          ((s * ((a - u) ^ 2 + 10 * (a - u)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hua] at hreal
      have hsub : (a : ℝ) - u ≤ a := sub_le_self _ (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hsub (show 0 ≤ (s : ℝ) by positivity)
      linarith only [hreal, hmul]
    have htotal := relative_small_odd_overhead_le (a := (a : ℝ)) (u := u) (q := q) (s := s) (t := t)
      (by exact_mod_cast ha) (by positivity) (by exact_mod_cast huq) (by exact_mod_cast hqa)
      (by exact_mod_cast hs) (by exact_mod_cast hsq) (by exact_mod_cast hst)
    have htime : (a : ℝ) + t + 1 = m := by
      exact_mod_cast (show a + t + 1 = m by omega)
    rw [htime] at htotal
    have hz : (z : ℝ) ≤ B := by
      dsimp [z, B]
      push_cast [Nat.cast_sub hua]
      linarith only [hweight, haction, htotal.trans hgap]
    calc
      _ ≤ (2 : ℝ) ^ z := by exact_mod_cast hterm
      _ = (2 : ℝ) ^ (z : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hz
  have hsize : min a q + 1 ≤ 2 ^ a :=
    (Nat.add_le_add_right (min_le_left a q) 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ range (min a q + 1), (2 : ℝ) ^ B := sum_le_sum hterms
    _ = ((min a q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ B := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [B]
      ring

end Erdos1160

/-- info: 'Erdos1160.relative_small_odd_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.relative_small_odd_coefficient_le
