module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Tactic.Ring

/-!
# Valuation weights for counts along a chief series
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The product of the triangular relator weights accumulated at each prime. -/
def chiefFactorWeight (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1).choose 3

/-- The cost of the irreducible action and the choice of the next kernel
order is controlled by the total prime multiplicity. -/
def chiefFactorEnvelope (n : ℕ) : ℕ :=
  n ^ (2 * n.primeFactorsList.length) * chiefFactorWeight n

private theorem choose_three_add_relator_le (a r : ℕ) :
    r * (a + 1).choose 2 + (a + 1).choose 3 ≤ (a + r + 1).choose 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, show a + (r + 1) + 1 = (a + r + 1) + 1 by omega,
      Nat.choose_succ_succ' (a + r + 1) 2]
    change _ ≤ (a + r + 1).choose 2 + (a + r + 1).choose 3
    have h := Nat.choose_le_choose 2 (show a + 1 ≤ a + r + 1 by omega)
    omega

/-- The triangular relation count for an elementary chief factor fits the
increase in the weight of its prime. Other prime valuations stay fixed. -/
theorem chiefFactorWeight_prime_pow_mul_le {p r q : ℕ} (hp : p.Prime) (hr : 0 < r) (hq : q ≠ 0) :
    p ^ (r * (q.factorization p + 1).choose 2) * chiefFactorWeight q ≤
      chiefFactorWeight (p ^ r * q) := by
  classical
  let S := insert p q.primeFactors
  let c (l : ℕ) := if l = p then p ^ (r * (q.factorization p + 1).choose 2) else 1
  have hpq0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hS : (p ^ r * q).primeFactors = S := by
    rw [Nat.primeFactors_mul hpq0 hq, Nat.primeFactors_prime_pow hr.ne' hp]
    simp [S]
  have hqWeight : (∏ l ∈ S, l ^ (q.factorization l + 1).choose 3) = chiefFactorWeight q := by
    by_cases hpq : p ∈ q.primeFactors
    · simp [S, hpq, chiefFactorWeight]
    · have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hpq)
      simp [S, prod_insert hpq, hz, chiefFactorWeight, Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  have hc : (∏ l ∈ S, c l) = p ^ (r * (q.factorization p + 1).choose 2) := by
    rw [prod_eq_single p]
    · simp [c]
    · intro l _ hl
      simp [c, hl]
    · intro hn
      exact False.elim (hn (mem_insert_self _ _))
  change p ^ (r * (q.factorization p + 1).choose 2) * chiefFactorWeight q ≤
    ∏ l ∈ (p ^ r * q).primeFactors, l ^ ((p ^ r * q).factorization l + 1).choose 3
  rw [hS, ← hqWeight, ← hc, ← prod_mul_distrib]
  apply prod_le_prod
  intro l _
  by_cases hl : l = p
  · subst l
    rw [show c p = p ^ (r * (q.factorization p + 1).choose 2) by simp [c],
      ← pow_add, Nat.factorization_mul hpq0 hq, Finsupp.add_apply, Nat.factorization_pow_self hp]
    have h := choose_three_add_relator_le (q.factorization p) r
    exact Nat.pow_le_pow_right hp.pos (by simpa [add_comm r] using h)
  · rw [show c l = 1 by simp [c, hl], one_mul, Nat.factorization_mul hpq0 hq, Finsupp.add_apply]
    have hz : (p ^ r).factorization l = 0 := by
      rw [hp.factorization_pow, Finsupp.single_apply]
      simp [Ne.symm hl]
    rw [hz, zero_add]

/-- Multiplying a child count by the action type bound, the triangular
relation count, and the ambient order gives at most the parent envelope. -/
theorem chiefFactorEnvelope_step_le {p r q : ℕ} (hp : p.Prime) (hr : 0 < r) (hq : q ≠ 0) :
    (p ^ r * q) * q * p ^ (r * (q.factorization p + 1).choose 2) * chiefFactorEnvelope q ≤
      chiefFactorEnvelope (p ^ r * q) := by
  let n := p ^ r * q
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hq)
  have hqn : q ≤ n := by
    dsimp [n]
    simpa using (Nat.mul_le_mul_right q (Nat.succ_le_of_lt (pow_pos hp.pos r)))
  have hlen := (Nat.perm_primeFactorsList_mul (pow_ne_zero r hp.ne_zero) hq).length_eq
  rw [hp.primeFactorsList_pow, List.length_append, List.length_replicate] at hlen
  change n.primeFactorsList.length = r + q.primeFactorsList.length at hlen
  have hcoeff : n * q * q ^ (2 * q.primeFactorsList.length) ≤ n ^ (2 * n.primeFactorsList.length) := by
    calc
      _ = n * q ^ (2 * q.primeFactorsList.length + 1) := by rw [pow_succ]; ring
      _ ≤ n * n ^ (2 * q.primeFactorsList.length + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqn _)
      _ = n ^ (2 * q.primeFactorsList.length + 2) := by
        rw [show 2 * q.primeFactorsList.length + 2 = (2 * q.primeFactorsList.length + 1) + 1 by omega,
          pow_succ n (2 * q.primeFactorsList.length + 1)]
        exact Nat.mul_comm _ _
      _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
  have hweight := chiefFactorWeight_prime_pow_mul_le hp hr hq
  change _ ≤ chiefFactorEnvelope n
  rw [chiefFactorEnvelope, chiefFactorEnvelope]
  calc
    _ = (n * q * q ^ (2 * q.primeFactorsList.length)) *
        (p ^ (r * (q.factorization p + 1).choose 2) * chiefFactorWeight q) := by ring
    _ ≤ _ := Nat.mul_le_mul hcoeff hweight

end Erdos1160

/-- info: 'Erdos1160.chiefFactorEnvelope_step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.chiefFactorEnvelope_step_le
