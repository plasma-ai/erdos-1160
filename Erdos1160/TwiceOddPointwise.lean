module

public import Erdos1160.TwiceOddHigmanBudget
import all Erdos1160.OddFifteenPointwise
import Erdos1160.PointwiseNine
import Erdos1160.TwiceOddAutomorphismBound
import Erdos1160.TwiceOddSmallActionBudget

/-!
# The pointwise comparison for orders twice an odd number

At the smaller cutoffs, the two-parts of the linear group orders control
the cost of the involutory action on the odd kernel. From exponent thirteen,
the Higman lower bounds absorb the square of the kernel order.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private def twiceOddSmallKernelBudget (m : ℕ) : ℕ :=
  if m ≤ 10 then smallOddChiefBudget m else earlyOddBudget m

private theorem g_two_mul_odd_le_g_two_pow_succ_small {q m : ℕ} (hq : Odd q)
    (hqm : q ≤ 2 ^ m) (hm : 9 ≤ m) (hm' : m ≤ 11) :
    g (2 * q) ≤ g (2 ^ (m + 1)) := by
  have hkernel : g q ≤ twiceOddSmallKernelBudget m := by
    unfold twiceOddSmallKernelBudget
    split
    · next h => exact g_odd_le_smallOddChiefBudget hq hqm (by omega) h
    · next h => exact g_odd_le_earlyOddBudget hq hqm (by omega) (by omega)
  have hcap : 2 ^ twiceOddSylowProductBits m * twiceOddSmallKernelBudget m ≤
      Higman.higmanLowerBoundEval (m + 1) := by
    interval_cases m <;> decide +kernel
  calc
    _ ≤ (∏ p ∈ q.primeFactors, sylowLinearBound 2 p (q.factorization p)) * g q :=
      g_two_mul_odd_le_sylow_product hq
    _ ≤ 2 ^ twiceOddSylowProductBits m * twiceOddSmallKernelBudget m :=
      Nat.mul_le_mul (twiceOddSylowProduct_le hq hqm hm hm') hkernel
    _ ≤ _ := hcap.trans (Higman.higmanLowerBoundEval_le _)

private theorem g_two_mul_odd_le_g_two_pow_succ_early {q m : ℕ} (hq : Odd q)
    (hqm : q ≤ 2 ^ m) (hm : 12 ≤ m) (hm' : m ≤ 14) :
    g (2 * q) ≤ g (2 ^ (m + 1)) := by
  have hq₂ : q ^ 2 ≤ 2 ^ (2 * m) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hqm _
  have hcap : 2 ^ (2 * m) * earlyOddBudget m ≤ Higman.higmanLowerBoundEval (m + 1) := by
    interval_cases m <;> decide +kernel
  calc
    _ ≤ q ^ 2 * g q := g_two_mul_odd_le_square_mul hq
    _ ≤ 2 ^ (2 * m) * earlyOddBudget m :=
      Nat.mul_le_mul hq₂ (g_odd_le_earlyOddBudget hq hqm (by omega) hm')
    _ ≤ _ := hcap.trans (Higman.higmanLowerBoundEval_le _)

/-- Every order twice an odd number satisfies the pointwise comparison at
each dyadic cutoff containing it. -/
theorem g_two_mul_odd_le_g_two_pow {q m : ℕ} (hq : Odd q) (hqm : 2 * q ≤ 2 ^ m) :
    g (2 * q) ≤ g (2 ^ m) := by
  by_cases hm : m ≤ 9
  · exact pointwise_le_nine (by have := hq.pos; positivity) hqm hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [pow_succ'] at hqm
  have hqk : q ≤ 2 ^ k := Nat.le_of_mul_le_mul_left hqm (by decide)
  by_cases hk : k ≤ 11
  · exact g_two_mul_odd_le_g_two_pow_succ_small hq hqk (by omega) hk
  by_cases hk' : k ≤ 14
  · exact g_two_mul_odd_le_g_two_pow_succ_early hq hqk (by omega) hk'
  exact (g_two_mul_odd_le_square_mul hq).trans
    (sq_mul_g_odd_le_g_two_pow_succ hq hqk (by omega))

/-- The pointwise comparison for orders of binary valuation one. -/
theorem g_le_g_two_pow_of_factorization_two_eq_one {n m : ℕ}
    (h₂ : n.factorization 2 = 1) (hnm : n ≤ 2 ^ m) : g n ≤ g (2 ^ m) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h₂
  let q := ordCompl[2] n
  have hq : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn
  have hprod : 2 ^ n.factorization 2 * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [h₂, pow_one] at hprod
  rw [← hprod] at hnm ⊢
  exact g_two_mul_odd_le_g_two_pow hq hnm

end Erdos1160

/-- info: 'Erdos1160.g_two_mul_odd_le_g_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_mul_odd_le_g_two_pow

/-- info: 'Erdos1160.g_le_g_two_pow_of_factorization_two_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_factorization_two_eq_one
