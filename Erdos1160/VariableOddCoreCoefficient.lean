module

public import Erdos1160.VariableOddCoreCount
import all Erdos1160.OddPrimeActionBudget
import Mathlib.Tactic.Ring

/-! # Binary logarithmic costs for variable odd-part group counts -/

@[expose] public section

namespace Erdos1160

/-- Every additional quotient generator is encoded by a permutation of the odd Sylow index. -/
theorem variable_odd_core_factorial_bits {q : ℕ} (hq : Odd q) :
    q.factorial ^ q.primeFactorsList.length ≤ 2 ^ (q * (q.log2 + 1) ^ 2) := by
  let s := q.log2 + 1
  have hlen : q.primeFactorsList.length ≤ q.log2 := (Nat.le_log2 hq.pos.ne').mpr
    ((two_pow_length_le_prod q.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hq.pos.ne'))
  have hfac : q.factorial ≤ 2 ^ (q * s) := by
    apply (Nat.factorial_le_pow q).trans
    rw [Nat.mul_comm q, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := q)).le _
  calc
    _ ≤ (2 ^ (q * s)) ^ s := (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by dsimp [s]; omega))
    _ = _ := by rw [← pow_mul]; congr 1; dsimp [s]; ring

/-- The natural coefficient for all groups on the order row fits an explicit power of two. -/
theorem variable_odd_core_coefficient_le_two_pow {a q : ℕ} (hq : Odd q) :
    (min a q + 1) * 2 ^ (a * q) * q.factorial ^ q.primeFactorsList.length * 2 ^ (a ^ 2) * (3 * q) ^ a ≤
      2 ^ (a + a * q + q * (q.log2 + 1) ^ 2 + a ^ 2 + a * (q.log2 + 3)) := by
  let s := q.log2 + 1
  have hcard : min a q + 1 ≤ 2 ^ a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have hthree : 3 * q ≤ 2 ^ (s + 2) := by
    rw [pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_le_mul (by decide : 3 ≤ 2 ^ 2) (Nat.lt_log2_self (n := q)).le
  have hmarked : (3 * q) ^ a ≤ 2 ^ (a * (q.log2 + 3)) := by
    rw [Nat.mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left hthree _
  simp only [pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hcard)
    (variable_odd_core_factorial_bits hq))) hmarked

end Erdos1160
