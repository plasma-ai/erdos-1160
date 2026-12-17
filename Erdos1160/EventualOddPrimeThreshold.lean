module

public import Erdos1160.EventualBoundedOddRemainder
import Erdos1160.OddPrimeActionBudget

/-! # The bounded-order count covers every odd part above the eighty-first binary logarithm -/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 8192 in
/-- The product of all odd primes below 64 saves 75 bits simultaneously. -/
theorem six_mul_card_primeFactors_le_log2_add_twenty_seven {q : ℕ} (hq : Odd q) :
    6 * q.primeFactors.card ≤ q.log2 + 27 := by
  let S := q.primeFactors
  let T := (range 64).filter (fun p => p.Prime ∧ Odd p)
  let I := S ∩ T
  let A := S \ I
  let B := T \ I
  have hIS : I ⊆ S := inter_subset_left
  have hIT : I ⊆ T := inter_subset_right
  have hT : T.card = 17 := by decide +kernel
  have hP : 2 ^ 75 ≤ ∏ p ∈ T, p := by decide +kernel
  have hA : 64 ^ A.card ≤ ∏ p ∈ A, p := by
    rw [← prod_const]
    refine prod_le_prod fun p hp => ?_
    obtain ⟨hpS, hpi⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hpi (mem_inter.mpr ⟨hpS, mem_filter.mpr ⟨mem_range.mpr h,
      Nat.prime_of_mem_primeFactors hpS, hq.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpS)⟩⟩)
  have hB : (∏ p ∈ B, p) ≤ 64 ^ B.card := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).le
  have hS : (∏ p ∈ S, p) ≤ q :=
    Nat.le_of_dvd hq.pos (Nat.prod_primeFactors_dvd q)
  have hAS : (∏ p ∈ A, p) * ∏ p ∈ I, p = ∏ p ∈ S, p := prod_sdiff hIS
  have hBT : (∏ p ∈ B, p) * ∏ p ∈ I, p = ∏ p ∈ T, p := prod_sdiff hIT
  have hexp : 75 + 6 * A.card < q.log2 + 1 + 6 * B.card := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ (75 + 6 * A.card) = 2 ^ 75 * 64 ^ A.card := by
        rw [pow_add, pow_mul]
        rfl
      _ ≤ (∏ p ∈ T, p) * ∏ p ∈ A, p := Nat.mul_le_mul hP hA
      _ = (∏ p ∈ S, p) * ∏ p ∈ B, p := by rw [← hAS, ← hBT]; ac_rfl
      _ ≤ q * 64 ^ B.card := Nat.mul_le_mul hS hB
      _ < 2 ^ (q.log2 + 1) * 64 ^ B.card :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
      _ = 2 ^ (q.log2 + 1 + 6 * B.card) := by
        rw [pow_add (2 : ℕ) (q.log2 + 1), pow_mul]
        rfl
  have ha : A.card + I.card = S.card := card_sdiff_add_card_eq_card hIS
  have hb : B.card + I.card = T.card := card_sdiff_add_card_eq_card hIT
  rw [hT] at hb
  change 6 * S.card ≤ q.log2 + 27
  omega

theorem boundedOddPartWithFewPrimes_of_log2_ge {Q n : ℕ} (hn : 0 < n)
    (hQ : oddPart n ≤ Q) (hl : 82 ≤ (oddPart n).log2) : BoundedOddPartWithFewPrimes Q n := by
  have h := six_mul_card_primeFactors_le_log2_add_twenty_seven (odd_oddPart hn.ne')
  exact ⟨hQ, by omega, by omega⟩

end Erdos1160
