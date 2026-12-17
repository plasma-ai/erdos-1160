module

public import Erdos1160.PrimeGroupCode
public import Erdos1160.PrimeSquareHighHigmanBudget
public import Erdos1160.PrimeSquareHighHigmanBudgetFrom256
public import Erdos1160.PrimeSquareLowHigmanBudget
public import Erdos1160.PrimeSquareLowHigmanBudgetFrom256
public import Erdos1160.Reduction

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Erdos1160

/-- The allowed binary exponents of the quotient by the Sylow two-core. -/
def primeSquareQuotientExponents (a p : ℕ) : Finset ℕ :=
  (Icc 1 a).filter fun u => 2 ^ u ≤ 2 * p ^ 2

/-- The relation digits and normalized actions for a binary kernel of order (2^r). -/
def primeSquareExtensionWeight (r u : ℕ) : ℕ :=
  min 3 u * r.choose 2 + r * (u + 1).choose 2 + 4 * r

/-- The contribution allowed for one binary quotient exponent. -/
noncomputable def primeSquareKernelTerm (r u p : ℕ) : ℕ :=
  2 * (2 * p ^ 2) ^ 3 * 2 ^ primeSquareExtensionWeight r u * g (2 ^ r)

private def PrimeSquareCoreBudget (C m : ℕ) : Prop :=
  ∀ r s u : ℕ, m = r + s → 0 < u → u + 5 ≤ s → 2 * u ≤ s + 1 →
    ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (↑(primeSquareExtensionWeight r u + 3 * s + 4) : ℝ) + 3 * (m : ℝ) ≤
        higmanExponent m

private theorem prime_square_core_presentation_bound {M C : ℕ} (hpower : PowerUpperBound M C)
    (r : ℕ) : (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ ((r + 1).choose 3 : ℝ) := by
  have hC : 1 ≤ C := by
    by_contra! hc
    have hz : C = 0 := by omega
    have h := hpower M (by omega)
    rw [hz, Nat.cast_zero, zero_mul] at h
    have h1 : (1 : ℝ) ≤ g (2 ^ M) := by exact_mod_cast one_le_g (Nat.two_pow_pos M)
    linarith only [h, h1]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  calc
    _ ≤ (2 : ℝ) ^ ((r + 1).choose 3 : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (PrimePresentation.g_prime_pow_le (p := 2) (n := r))
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC)

private theorem mul_prime_square_kernel_term_le {C a p m u L : ℕ}
    (hm : 7 ≤ m) (hcore : PrimeSquareCoreBudget C m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 2 < 2 ^ m)
    (hu : u ∈ primeSquareQuotientExponents a p) :
    L * 2 ^ m * 2 ^ m * primeSquareKernelTerm (a - u) u p ≤ g (2 ^ m) := by
  obtain ⟨huI, huP⟩ := mem_filter.mp hu
  obtain ⟨hu1, hua⟩ := mem_Icc.mp huI
  let r := a - u
  let s := m - r
  let w := primeSquareExtensionWeight r u + 3 * s + 4
  have hra : r + u = a := Nat.sub_add_cancel hua
  have ham : a + 5 ≤ m := by
    have hp16 : (2 : ℕ) ^ 4 ≤ p ^ 2 := calc
      _ = 4 ^ 2 := by decide
      _ ≤ _ := Nat.pow_le_pow_left (by omega : 4 ≤ p) 2
    have h := (Nat.mul_le_mul_left (2 ^ a) hp16).trans_lt hn
    rw [← pow_add] at h
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have hrm : r ≤ m := (Nat.sub_le _ _).trans (by omega)
  have hsum : m = r + s := (Nat.add_sub_of_le hrm).symm
  have hus : u + 5 ≤ s := by omega
  have hbs : a + (s - u) = m := by omega
  have hp2 : p ^ 2 ≤ 2 ^ (s - u) := by
    rw [← hbs, pow_add] at hn
    exact (Nat.lt_of_mul_lt_mul_left hn).le
  have hu2 : 2 * u ≤ s + 1 := by
    have h : (2 : ℕ) ^ u ≤ 2 ^ (s - u + 1) := by
      rw [pow_succ, mul_comm]
      exact huP.trans (Nat.mul_le_mul_left 2 hp2)
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have hpB : 2 * p ^ 2 ≤ 2 ^ (s + 1) := calc
    _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 (hp2.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
    _ = _ := by rw [pow_succ (2 : ℕ) s, mul_comm]
  have hcoeff : 2 * (2 ^ (s + 1)) ^ 3 = (2 : ℕ) ^ (3 * s + 4) := by
    calc
      _ = 2 ^ 1 * 2 ^ ((s + 1) * 3) := by rw [pow_one, pow_mul]
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hterm : primeSquareKernelTerm r u p ≤ 2 ^ w * g (2 ^ r) := by
    unfold primeSquareKernelTerm
    calc
      _ ≤ 2 * (2 ^ (s + 1)) ^ 3 * 2 ^ primeSquareExtensionWeight r u * g (2 ^ r) := by
        gcongr
      _ = _ := by
        rw [hcoeff, ← pow_add]
        rw [show 3 * s + 4 + primeSquareExtensionWeight r u = w by dsimp only [w]; omega]
  have htermR : (primeSquareKernelTerm r u p : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) * g (2 ^ r) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hterm
  obtain ⟨e, he, hgap⟩ := hcore r s u hsum (by omega) hus hu2
  have hweighted : (primeSquareKernelTerm r u p : ℝ) ≤ C * (2 : ℝ) ^ (e + w) := by
    calc
      _ ≤ (2 : ℝ) ^ (w : ℝ) * g (2 ^ r) := htermR
      _ ≤ (2 : ℝ) ^ (w : ℝ) * (C * (2 : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [Real.rpow_add two_pos]; ring
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
      primeSquareKernelTerm r u p ≤ g (2 ^ m) := by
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
      _ ≤ _ := higman_lower_bound hm
  simp only [Real.rpow_natCast] at hre
  exact_mod_cast hre

private theorem mul_prime_square_order_count_le_of_core_budget {C a p m L q : ℕ}
    (hm : 7 ≤ m) (hcore : PrimeSquareCoreBudget C m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 2 < 2 ^ m)
    (hcount : q ≤ ∑ u ∈ primeSquareQuotientExponents a p, primeSquareKernelTerm (a - u) u p) :
    L * 2 ^ m * q ≤ g (2 ^ m) := by
  let U := primeSquareQuotientExponents a p
  have hp2pos : 0 < p ^ 2 := pow_pos (by omega : 0 < p) _
  have ham : a < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.le_mul_of_pos_right _ hp2pos).trans_lt hn
  have hU : U.card ≤ 2 ^ m := by
    apply (card_filter_le (Icc 1 a) _).trans
    rw [Nat.card_Icc]
    exact (by omega : a + 1 - 1 ≤ m).trans (Nat.lt_two_pow_self (n := m)).le
  have hs : L * 2 ^ m * 2 ^ m * (∑ u ∈ U, primeSquareKernelTerm (a - u) u p) ≤
      2 ^ m * g (2 ^ m) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _u ∈ U, g (2 ^ m) := sum_le_sum fun _ hu =>
        mul_prime_square_kernel_term_le hm hcore hbudget hp hn hu
      _ = U.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hU
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ ≤ 2 ^ m * (L * 2 ^ m * (∑ u ∈ U, primeSquareKernelTerm (a - u) u p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ = L * 2 ^ m * 2 ^ m * (∑ u ∈ U, primeSquareKernelTerm (a - u) u p) := by ring
    _ ≤ _ := hs

/-- The weighted counts over all possible binary core orders fit a fixed
share of the large odd-part sum, with one factor (2^m) reserved for orders. -/
theorem mul_prime_square_order_count_le {M C a p m L q : ℕ}
    (hpower : PowerUpperBound M C) (hm : 515 ≤ m) (hM : 25 * M ≤ 18 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 2 < 2 ^ m)
    (hcount : q ≤ ∑ u ∈ primeSquareQuotientExponents a p, primeSquareKernelTerm (a - u) u p) :
    L * 2 ^ m * q ≤ g (2 ^ m) := by
  apply mul_prime_square_order_count_le_of_core_budget (by omega) _ hbudget hp hn hcount
  intro r s u hsum hu hus hu2
  by_cases hr : 25 * r ≤ 18 * m
  · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r,
      higmanExponent_prime_square_low hsum hm hr hu2⟩
  · exact ⟨higmanExponent (r + 1) - r, hpower r (by omega),
      higmanExponent_prime_square_high hsum hm (by omega) hu hus hu2⟩

/-- The same extension count fits the large odd-part budget from exponent
256 when the binary power upper bound begins early enough. -/
theorem mul_prime_square_order_count_le_from_256 {M C a p m L q : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : 5 ≤ p) (hn : 2 ^ a * p ^ 2 < 2 ^ m)
    (hcount : q ≤ ∑ u ∈ primeSquareQuotientExponents a p, primeSquareKernelTerm (a - u) u p) :
    L * 2 ^ m * q ≤ g (2 ^ m) := by
  apply mul_prime_square_order_count_le_of_core_budget (by omega) _ hbudget hp hn hcount
  intro r s u hsum hu hus hu2
  by_cases hr : 10 * r ≤ 7 * m
  · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r,
      higmanExponent_prime_square_low_from_256 hsum hm hr hu2⟩
  · exact ⟨higmanExponent (r + 1) - r, hpower r (by omega),
      higmanExponent_prime_square_high_from_256 hsum hm (by omega) hu hus hu2⟩

end Erdos1160

/-- info: 'Erdos1160.mul_prime_square_order_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_prime_square_order_count_le

/-- info: 'Erdos1160.mul_prime_square_order_count_le_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_prime_square_order_count_le_from_256
