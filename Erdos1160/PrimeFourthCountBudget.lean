module

public import Erdos1160.PrimeFourthHigmanBudgetFrom256
public import Erdos1160.Reduction

import all Erdos1160.PrimeSquareCountBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Erdos1160

/-- The allowed binary exponents of the quotient by the Sylow two-core. -/
def primeFourthQuotientExponents (a p : ℕ) : Finset ℕ :=
  (Icc 1 a).filter fun u => 2 ^ u ≤ 8 * p ^ 4

/-- The relation digits and normalized actions for a binary kernel of order (2^r). -/
def primeFourthExtensionWeight (r u : ℕ) : ℕ :=
  min 6 u * r.choose 2 + r * (u + 1).choose 2 + 8 * r

/-- The contribution allowed for one binary quotient exponent. -/
noncomputable def primeFourthKernelTerm (r u p : ℕ) : ℕ :=
  p ^ 10 * (8 * p ^ 4) ^ 6 * 2 ^ primeFourthExtensionWeight r u * g (2 ^ r)

private theorem mul_prime_fourth_kernel_term_le {M C a p m u L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 4 < 2 ^ m)
    (hu : u ∈ primeFourthQuotientExponents a p) :
    L * 2 ^ m * 2 ^ m * primeFourthKernelTerm (a - u) u p ≤ g (2 ^ m) := by
  obtain ⟨huI, huP⟩ := mem_filter.mp hu
  obtain ⟨hu1, hua⟩ := mem_Icc.mp huI
  let r := a - u
  let s := m - r
  let w := primeFourthExtensionWeight r u + 9 * s + 18
  have hra : r + u = a := Nat.sub_add_cancel hua
  have ham : a + 10 ≤ m := by
    have hp512 : (2 : ℕ) ^ 9 ≤ p ^ 4 :=
      (show (2 : ℕ) ^ 9 ≤ 5 ^ 4 by decide).trans (Nat.pow_le_pow_left hp 4)
    have h := (Nat.mul_le_mul_left (2 ^ a) hp512).trans_lt hn
    rw [← pow_add] at h
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have hrm : r ≤ m := (Nat.sub_le _ _).trans (by omega)
  have hsum : m = r + s := (Nat.add_sub_of_le hrm).symm
  have hus : u + 10 ≤ s := by omega
  have hbs : a + (s - u) = m := by omega
  have hp2 : p ^ 4 < 2 ^ (s - u) := by
    rw [← hbs, pow_add] at hn
    exact Nat.lt_of_mul_lt_mul_left hn
  have hp2s : p ^ 4 ≤ 2 ^ s :=
    hp2.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  have hu2 : 2 * u ≤ s + 2 := by
    have h : (2 : ℕ) ^ u < 2 ^ (s - u + 3) := by
      rw [pow_add, Nat.mul_comm]
      exact huP.trans_lt (Nat.mul_lt_mul_of_pos_left hp2 (by decide))
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have hpB : 8 * p ^ 4 ≤ 2 ^ (s + 3) := by
    rw [pow_add, Nat.mul_comm (2 ^ s) (2 ^ 3)]
    exact Nat.mul_le_mul_left 8 hp2s
  have hp10 : p ^ 10 ≤ 2 ^ (3 * s) := calc
    _ ≤ p ^ (4 * 3) := Nat.pow_le_pow_right (by omega : 0 < p) (by decide)
    _ = (p ^ 4) ^ 3 := by rw [pow_mul]
    _ ≤ (2 ^ s) ^ 3 := Nat.pow_le_pow_left hp2s 3
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hcoeff : 2 ^ (3 * s) * (2 ^ (s + 3)) ^ 6 = (2 : ℕ) ^ (9 * s + 18) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hterm : primeFourthKernelTerm r u p ≤ 2 ^ w * g (2 ^ r) := by
    unfold primeFourthKernelTerm
    calc
      _ ≤ 2 ^ (3 * s) * (2 ^ (s + 3)) ^ 6 * 2 ^ primeFourthExtensionWeight r u * g (2 ^ r) := by
        gcongr
      _ = _ := by
        rw [hcoeff, ← pow_add]
        rw [show 9 * s + 18 + primeFourthExtensionWeight r u = w by dsimp only [w]; omega]
  have htermR : (primeFourthKernelTerm r u p : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) * g (2 ^ r) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hterm
  have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hr : 10 * r ≤ 7 * m
    · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r,
        higmanExponent_prime_fourth_low_from_256 hsum hm hr hu2⟩
    · exact ⟨higmanExponent (r + 1) - r, hpower r (by omega),
        higmanExponent_prime_fourth_high_from_256 hsum hm (by omega) (by omega) hus hu2⟩
  obtain ⟨e, he, hgap⟩ := hcore
  have hweighted : (primeFourthKernelTerm r u p : ℝ) ≤ C * (2 : ℝ) ^ (e + w) := by
    calc
      _ ≤ (2 : ℝ) ^ (w : ℝ) * g (2 ^ r) := htermR
      _ ≤ (2 : ℝ) ^ (w : ℝ) * (C * (2 : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [Real.rpow_add two_pos]; ring
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
      primeFourthKernelTerm r u p ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (e + w)) := by
        gcongr
      _ = (L * C : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (e + w) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (e + w) := by gcongr
      _ = (2 : ℝ) ^ (e + w + 3 * (m : ℝ)) := by
        repeat rw [← Real.rpow_add two_pos]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  simp only [Real.rpow_natCast] at hre
  exact_mod_cast hre

/-- The weighted prime-fourth-power counts fit the dyadic budget from exponent 256.
One factor (2^m) remains available for the sum over orders. -/
theorem mul_prime_fourth_order_count_le {M C a p m L q : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 4 < 2 ^ m)
    (hcount : q ≤ ∑ u ∈ primeFourthQuotientExponents a p, primeFourthKernelTerm (a - u) u p) :
    L * 2 ^ m * q ≤ g (2 ^ m) := by
  let U := primeFourthQuotientExponents a p
  have hp2pos : 0 < p ^ 4 := pow_pos (by omega : 0 < p) _
  have ham : a < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.le_mul_of_pos_right _ hp2pos).trans_lt hn
  have hU : U.card ≤ 2 ^ m := by
    apply (card_filter_le (Icc 1 a) _).trans
    rw [Nat.card_Icc]
    exact (by omega : a + 1 - 1 ≤ m).trans (Nat.lt_two_pow_self (n := m)).le
  have hs : L * 2 ^ m * 2 ^ m * (∑ u ∈ U, primeFourthKernelTerm (a - u) u p) ≤
      2 ^ m * g (2 ^ m) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _u ∈ U, g (2 ^ m) := sum_le_sum fun _ hu =>
        mul_prime_fourth_kernel_term_le hpower hm hM hbudget hp hn hu
      _ = U.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hU
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ ≤ 2 ^ m * (L * 2 ^ m * (∑ u ∈ U, primeFourthKernelTerm (a - u) u p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ = L * 2 ^ m * 2 ^ m * (∑ u ∈ U, primeFourthKernelTerm (a - u) u p) := by ring
    _ ≤ _ := hs

end Erdos1160

/-- info: 'Erdos1160.mul_prime_fourth_order_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_prime_fourth_order_count_le
