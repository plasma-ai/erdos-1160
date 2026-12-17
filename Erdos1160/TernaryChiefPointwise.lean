module

public import Erdos1160.Definitions
public import Erdos1160.HigmanClassTwoEffective
import Erdos1160.PowerMonotone
import Erdos1160.SmallValues
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

import Mathlib.Data.Nat.Log

/-!
# The solvable count for small powers of two times powers of three

A chief factor of a group of order `2^a p^b` reduces just one exponent.
This gives a two-variable recurrence. For `p = 3` a short table of powers of
two bounds the recurrence on a rectangle. It suffices to check each entry
against the explicit Higman bound at the first cutoff that contains the order.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem multiplicity_two {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (a b : ℕ) :
    (2 ^ a * p ^ b).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (hp.odd_of_ne_two hp₂).pow.not_two_dvd_nat, add_zero]

private theorem multiplicity_odd {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (a b : ℕ) :
    (2 ^ a * p ^ b).factorization p = b := by
  have h : ¬ p ∣ 2 ^ a := fun h =>
    hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h,
    Nat.factorization_pow_self hp, zero_add]

private theorem prime_power_cover {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (a b : ℕ) :
    (2 ^ a * p ^ b).divisors.filter IsPrimePow ⊆
      (range a).image (fun i => 2 ^ (a - i)) ∪ (range b).image (fun j => p ^ (b - j)) := by
  intro d hd
  obtain ⟨hd, h⟩ := mem_filter.mp hd
  obtain ⟨s, r, hs, hr, rfl⟩ := (isPrimePow_nat_iff d).mp h
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  have hle := (hs.pow_dvd_iff_le_factorization hn).mp hd
  rcases hs.dvd_mul.mp ((dvd_pow_self s hr.ne').trans hd) with h₂ | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h₂)
    rw [multiplicity_two hp hp₂] at hle
    exact mem_union_left _ (mem_image.mpr ⟨a - r, mem_range.mpr (by omega), by
      rw [show a - (a - r) = r by omega]⟩)
  · have he := (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hodd)
    subst s
    rw [multiplicity_odd hp hp₂] at hle
    exact mem_union_right _ (mem_image.mpr ⟨b - r, mem_range.mpr (by omega), by
      rw [show b - (b - r) = r by omega]⟩)

private theorem sum_prime_powers_le {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (a b : ℕ) (f : ℕ → ℕ) :
    (∑ d ∈ (2 ^ a * p ^ b).divisors.filter IsPrimePow, f d) ≤
      (∑ i ∈ range a, f (2 ^ (a - i))) + ∑ j ∈ range b, f (p ^ (b - j)) := by
  have hinj {s k : ℕ} (hs : s.Prime) :
      Set.InjOn (fun i => s ^ (k - i)) ↑(range k) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h := Nat.pow_right_injective hs.one_lt he
    omega
  refine (sum_le_sum_of_subset (f := f) (prime_power_cover hp hp₂ a b)).trans ?_
  rw [← sum_image (hinj Nat.prime_two), ← sum_image (hinj hp),
    ← sum_union_inter]
  exact Nat.le_add_right _ _

private def pairStep (p : ℕ) (B : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  (∑ i ∈ range a, B i b * (refinedChiefActionCount (2 ^ (a - i)) (2 ^ i * p ^ b) *
    (2 ^ (a - i)) ^ (i + 1).choose 2)) +
  ∑ j ∈ range b, B a j * (refinedChiefActionCount (p ^ (b - j)) (2 ^ a * p ^ j) *
    (p ^ (b - j)) ^ (j + 1).choose 2)

private theorem solvable_le_of_pairStep {p A B : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (cost : ℕ → ℕ → ℕ) (hpos : ∀ i ≤ A, ∀ j ≤ B, 1 ≤ cost i j)
    (hstep : ∀ i ≤ A, ∀ j ≤ B, pairStep p cost i j ≤ cost i j)
    (a b : ℕ) (ha : a ≤ A) (hb : b ≤ B) :
    gWith (fun G => Group.IsSolvable G) (2 ^ a * p ^ b) ≤ cost a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a iha =>
    induction b using Nat.strong_induction_on with
    | h b ihb =>
      let n := 2 ^ a * p ^ b
      by_cases hn : 1 < n
      · let f (d : ℕ) := gWith (fun G => Group.IsSolvable G) (n / d) *
          (refinedChiefActionCount d (n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2)
        refine (gWith_solvable_le_sum_refined_chief_factors n hn).trans ?_
        refine (sum_prime_powers_le hp hp₂ a b f).trans ?_
        refine le_trans ?_ (hstep a ha b hb)
        apply Nat.add_le_add
        · refine sum_le_sum fun i hi => ?_
          have hi' := mem_range.mp hi
          have he : n / 2 ^ (a - i) = 2 ^ i * p ^ b := by
            have hn' : n = 2 ^ (a - i) * (2 ^ i * p ^ b) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi'.le]
            rw [hn', Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          dsimp only [f]
          rw [he, Nat.prime_two.pow_minFac (Nat.sub_pos_of_lt hi').ne',
            multiplicity_two hp hp₂]
          apply Nat.mul_le_mul_right
          exact iha i hi' b (hi'.le.trans ha) hb
        · refine sum_le_sum fun j hj => ?_
          have hj' := mem_range.mp hj
          have he : n / p ^ (b - j) = 2 ^ a * p ^ j := by
            have hn' : n = p ^ (b - j) * (2 ^ a * p ^ j) := by
              rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj'.le]
            rw [hn', Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
          dsimp only [f]
          rw [he, hp.pow_minFac (Nat.sub_pos_of_lt hj').ne', multiplicity_odd hp hp₂]
          apply Nat.mul_le_mul_right
          exact ihb j hj' (hj'.le.trans hb)
      · have hp₀ := hp.pos
        have he : n = 1 := by
          have : 0 < n := by
            dsimp [n]
            positivity
          omega
        change gWith _ n ≤ _
        rw [he]
        exact gWith_solvable_one_le.trans (hpos a ha b hb)

/-- Each row fixes the exponent of two. Column `b` gives the exponent of
a power of two bounding the number of solvable groups of order `2^a 3^b`. -/
private def ternaryBound (a b : ℕ) : ℕ :=
  let rows : List (List ℕ) := [
    [0, 0, 2, 8, 18, 35, 59, 93, 138, 196, 268, 356, 461, 585, 730, 897, 1088],
    [0, 2, 5, 12, 23, 41, 66, 101, 147, 206, 279, 368, 474, 599, 745, 913, 1105],
    [2, 5, 9, 17, 29, 48, 74, 110, 157, 217, 291, 381, 488, 614, 761, 930, 1123],
    [6, 10, 15, 24, 37, 57, 84, 121, 169, 230, 305, 396, 504, 631, 779, 949, 1143]]
  2 ^ ((rows[a]?.getD [])[b]?.getD 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem ternary_bound_step :
    ∀ a : Fin 4, ∀ b : Fin 17, pairStep 3 ternaryBound a b ≤ ternaryBound a b := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem ternary_comparisons :
    ∀ a : Fin 4, ∀ b : Fin 17, 2 ≤ a.val →
      ternaryBound a b ≤
        Higman.higmanLowerBoundEval (max 16 (Nat.clog 2 (2 ^ a.val * 3 ^ b.val))) :=
  by decide +kernel

/-- The small binary exponents at orders supported on two and three. -/
theorem solvable_ternary_pointwise {a b m : ℕ} (hm : 16 ≤ m) (ht : m < 27)
    (ha₂ : 2 ≤ a) (ha : a ≤ 3) (hnm : 2 ^ a * 3 ^ b ≤ 2 ^ m) :
    gWith (fun G => Group.IsSolvable G) (2 ^ a * 3 ^ b) ≤ g (2 ^ m) := by
  have hb : b < 17 := by
    by_contra! h
    have hp := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))
    exact (by decide : ¬ 3 ^ 17 ≤ 2 ^ 26)
      (hp.trans (hnm.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hs := solvable_le_of_pairStep Nat.prime_three (by decide) ternaryBound
    (fun i _ j _ => Nat.two_pow_pos _)
    (fun i hi j hj => ternary_bound_step ⟨i, by omega⟩ ⟨j, by omega⟩)
    a b (A := 3) (B := 16) ha (by omega)
  have hk := max_le hm (Nat.clog_le_of_le_pow hnm)
  exact hs.trans ((ternary_comparisons ⟨a, by omega⟩ ⟨b, hb⟩ ha₂).trans
    ((Higman.higmanLowerBoundEval_le _).trans (g_pow_mono hk)))

end Erdos1160

/-- info: 'Erdos1160.solvable_ternary_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_ternary_pointwise
