module

public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Prime factor budgets for odd actions

The number of distinct odd primes governs the cost of recording one
conjugating automorphism for each Sylow restriction.
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 8192 in
/-- Primes at least 128 contribute at least seven binary logarithm bits.
The smaller odd primes contribute at most 66 bits of deficit in total. -/
theorem seven_mul_card_primeFactors_le_log2_add_of_odd {q : ℕ} (hq : Odd q) :
    7 * q.primeFactors.card ≤ q.log2 + 66 := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hlogs : (∑ p ∈ q.primeFactors, p.log2) ≤ q.log2 := by
    apply (Nat.le_log2 hq0).mpr
    rw [← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod fun p hp =>
        (Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mp le_rfl
      _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.prod_primeFactors_dvd q)
  let s := q.primeFactors.filter (fun p => p < 128)
  let t := (range 128).filter (fun p => p.Prime ∧ Odd p)
  have hst : s ⊆ t := by
    intro p hp
    obtain ⟨hpq, hsmall⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr hsmall, Nat.prime_of_mem_primeFactors hpq,
      hq.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpq)⟩
  have hfilter : (∑ p ∈ q.primeFactors, (7 - p.log2)) = ∑ p ∈ s, (7 - p.log2) := by
    rw [show s = q.primeFactors.filter (fun p => p < 128) from rfl, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    split_ifs with hsmall
    · rfl
    · have hlarge : 7 ≤ p.log2 :=
        (Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mpr (by omega)
      exact Nat.sub_eq_zero_of_le hlarge
  have hdeficit : (∑ p ∈ s, (7 - p.log2)) ≤ 66 := calc
    _ ≤ ∑ p ∈ t, (7 - p.log2) := sum_le_sum_of_subset hst
    _ = 66 := by decide +kernel
  rw [← hfilter] at hdeficit
  calc
    7 * q.primeFactors.card = ∑ _ ∈ q.primeFactors, 7 := by simp [mul_comm]
    _ ≤ ∑ p ∈ q.primeFactors, (p.log2 + (7 - p.log2)) := sum_le_sum fun p _ => by omega
    _ ≤ q.log2 + 66 := by rw [sum_add_distrib]; exact Nat.add_le_add hlogs hdeficit

set_option maxRecDepth 8192 in
/-- The product of all odd primes below 128 saves 160 bits simultaneously. -/
theorem seven_mul_card_primeFactors_le_log2_add_fifty {q : ℕ} (hq : Odd q) :
    7 * q.primeFactors.card ≤ q.log2 + 50 := by
  let S := q.primeFactors
  let T := (range 128).filter (fun p => p.Prime ∧ Odd p)
  let I := S ∩ T
  let A := S \ I
  let B := T \ I
  have hIS : I ⊆ S := inter_subset_left
  have hIT : I ⊆ T := inter_subset_right
  have hT : T.card = 30 := by decide +kernel
  have hP : 2 ^ 160 ≤ ∏ p ∈ T, p := by decide +kernel
  have hA : 128 ^ A.card ≤ ∏ p ∈ A, p := by
    rw [← prod_const]
    refine prod_le_prod fun p hp => ?_
    obtain ⟨hpS, hpi⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hpi (mem_inter.mpr ⟨hpS, mem_filter.mpr ⟨mem_range.mpr h,
      Nat.prime_of_mem_primeFactors hpS, hq.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpS)⟩⟩)
  have hB : (∏ p ∈ B, p) ≤ 128 ^ B.card := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).le
  have hS : (∏ p ∈ S, p) ≤ q :=
    Nat.le_of_dvd hq.pos (Nat.prod_primeFactors_dvd q)
  have hAS : (∏ p ∈ A, p) * ∏ p ∈ I, p = ∏ p ∈ S, p := prod_sdiff hIS
  have hBT : (∏ p ∈ B, p) * ∏ p ∈ I, p = ∏ p ∈ T, p := prod_sdiff hIT
  have hexp : 160 + 7 * A.card < q.log2 + 1 + 7 * B.card := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ (160 + 7 * A.card) = 2 ^ 160 * 128 ^ A.card := by
        rw [pow_add, pow_mul]
        rfl
      _ ≤ (∏ p ∈ T, p) * ∏ p ∈ A, p := Nat.mul_le_mul hP hA
      _ = (∏ p ∈ S, p) * ∏ p ∈ B, p := by rw [← hAS, ← hBT]; ac_rfl
      _ ≤ q * 128 ^ B.card := Nat.mul_le_mul hS hB
      _ < 2 ^ (q.log2 + 1) * 128 ^ B.card :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
      _ = 2 ^ (q.log2 + 1 + 7 * B.card) := by
        rw [pow_add (2 : ℕ) (q.log2 + 1), pow_mul]
        rfl
  have ha : A.card + I.card = S.card := card_sdiff_add_card_eq_card hIS
  have hb : B.card + I.card = T.card := card_sdiff_add_card_eq_card hIT
  rw [hT] at hb
  change 7 * S.card ≤ q.log2 + 50
  omega

private theorem two_pow_length_le_prod (xs : List ℕ) (hxs : ∀ p ∈ xs, 2 ≤ p) :
    2 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons, pow_succ, List.prod_cons, mul_comm]
    exact Nat.mul_le_mul (hxs p (by simp)) (ih fun q hq => hxs q (by simp [hq]))

/-- A factor of size `2 ^ (r ^ 2)` per distinct prime and `4 ^ r` per prime
with multiplicity fits this linear-in-logarithm exponent budget. -/
theorem odd_prime_action_exponent_le {q r : ℕ} (hq : Odd q) (hlarge : 165 ≤ q.log2) :
    5 * (r ^ 2 * q.primeFactors.card + 2 * r * q.primeFactorsList.length) ≤
      q.log2 * (r ^ 2 + 10 * r) := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hcard := seven_mul_card_primeFactors_le_log2_add_of_odd hq
  have hdistinct : 5 * q.primeFactors.card ≤ q.log2 := by omega
  have hlength : q.primeFactorsList.length ≤ q.log2 := by
    apply (Nat.le_log2 hq0).mpr
    exact (two_pow_length_le_prod q.primeFactorsList
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hq0)
  calc
    _ = (r ^ 2) * (5 * q.primeFactors.card) + (10 * r) * q.primeFactorsList.length := by ring
    _ ≤ r ^ 2 * q.log2 + (10 * r) * q.log2 := Nat.add_le_add
      (Nat.mul_le_mul_left _ hdistinct) (Nat.mul_le_mul_left _ hlength)
    _ = _ := by ring

end Erdos1160

/-- info: 'Erdos1160.odd_prime_action_exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_prime_action_exponent_le
