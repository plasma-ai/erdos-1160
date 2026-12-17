module

public import Erdos1160.ChiefFactorWeight
public import Erdos1160.SolvableChiefFactorRecurrence

import Erdos1160.SmallValues
import Mathlib.Tactic.Ring

/-!
# Upper bounds from the chief-factor recurrence
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A class count with the chief-factor recurrence is bounded by its count
at the terminal order times the envelope, with the terminal envelope
cleared from the denominator. -/
theorem mul_chiefFactorEnvelope_le_of_recurrence (S : ℕ → ℕ) (k : ℕ)
    (hzero : ∀ n, 0 < n → n < k → S n = 0)
    (hstep : ∀ n, k < n → 1 < n → S n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
      S (n / d) * ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2))
    (n : ℕ) (hn : 0 < n) (hk : 0 < k) :
    S n * chiefFactorEnvelope k ≤ S k * chiefFactorEnvelope n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnk : n ≤ k
    · rcases hnk.lt_or_eq with hlt | rfl
      · simp [hzero n hn hlt]
      · rfl
    · have hkn : k < n := lt_of_not_ge hnk
      let D := n.divisors.filter IsPrimePow
      let A (d : ℕ) := (n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2
      have hbranch (d : ℕ) (hd : d ∈ D) :
          n * (S (n / d) * A d) * chiefFactorEnvelope k ≤ S k * chiefFactorEnvelope n := by
        have hdiv := Finset.mem_filter.mp hd
        have hdn := Nat.dvd_of_mem_divisors hdiv.1
        have hd1 : 1 < d := by
          have := hdiv.2.ne_zero
          have := hdiv.2.ne_one
          omega
        have hprod := Nat.mul_div_cancel' hdn
        have hq : n / d ≠ 0 := by
          intro hz
          exact hn.ne' (by simpa [hz] using hprod.symm)
        have hq_lt : n / d < n := Nat.div_lt_self hn hd1
        have hp : d.minFac.Prime := Nat.minFac_prime hdiv.2.ne_one
        have hr : 0 < d.factorization d.minFac :=
          hp.factorization_pos_of_dvd hdiv.2.ne_zero (Nat.minFac_dvd d)
        have hpow := hdiv.2.minFac_pow_factorization_eq
        have hweight := chiefFactorEnvelope_step_le hp hr hq
        rw [pow_mul, hpow, hprod] at hweight
        calc
          _ = n * A d * (S (n / d) * chiefFactorEnvelope k) := by ring
          _ ≤ n * A d * (S k * chiefFactorEnvelope (n / d)) :=
            Nat.mul_le_mul_left _ (ih _ hq_lt hq.pos)
          _ = S k * (n * (n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2 *
              chiefFactorEnvelope (n / d)) := by unfold A; ring
          _ ≤ _ := Nat.mul_le_mul_left _ hweight
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        n * (S n * chiefFactorEnvelope k) ≤ n * ((∑ d ∈ D, S (n / d) * A d) * chiefFactorEnvelope k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hstep n hkn (by omega)))
        _ = ∑ d ∈ D, n * (S (n / d) * A d) * chiefFactorEnvelope k := by
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ _ ∈ D, S k * chiefFactorEnvelope n := sum_le_sum hbranch
        _ = D.card * (S k * chiefFactorEnvelope n) := by simp
        _ ≤ n * (S k * chiefFactorEnvelope n) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self n))

/-- The chief-factor envelope bounds the number of solvable groups at
each positive order. -/
theorem gWith_solvable_le_chiefFactorEnvelope (n : ℕ) (hn : 0 < n) :
    gWith (fun G => Group.IsSolvable G) n ≤ chiefFactorEnvelope n := by
  let S (q : ℕ) := gWith (fun G => Group.IsSolvable G) q
  have hS1 : S 1 ≤ 1 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1)).trans_eq g_one
  have hE1 : chiefFactorEnvelope 1 = 1 := by simp [chiefFactorEnvelope, chiefFactorWeight]
  have hbound := mul_chiefFactorEnvelope_le_of_recurrence S 1
    (fun _ hpos hlt => (by omega : False).elim)
    (fun q _ hq => gWith_solvable_le_sum_chief_factors q hq) n hn (by decide)
  rw [hE1, Nat.mul_one] at hbound
  exact hbound.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (chiefFactorEnvelope n) hS1)

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_chiefFactorEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_chiefFactorEnvelope
