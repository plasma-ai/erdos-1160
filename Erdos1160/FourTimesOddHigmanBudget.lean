module

public import Erdos1160.TwiceOddHigmanBudget
import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.FinitePrimePowerRemainder
import all Erdos1160.OddFifteenPointwise
import all Erdos1160.OddMixedPointwiseMiddle
import all Erdos1160.OddOrderChiefEnvelope
import all Erdos1160.OddPrimePowerPointwise
import all Erdos1160.TwiceOddHigmanBudget

/-!
# The Higman budget for four times an odd order
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem five_le_prime_dvd_of_odd_of_not_three_dvd {q p : ℕ} (hq : Odd q)
    (h₃ : ¬ 3 ∣ q) (hp : p.Prime) (hpq : p ∣ q) : 5 ≤ p := by
  have h₂ : p ≠ 2 := fun h => hq.not_two_dvd_nat (h ▸ hpq)
  have h₃' : p ≠ 3 := fun h => h₃ (h ▸ hpq)
  have h₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have := hp.two_le
  omega

private theorem mixed_prime_exponent_lt_length {n p : ℕ} (hn : 2 ≤ n)
    (hmixed : ¬ IsPrimePow n) : n.factorization p < n.primeFactorsList.length := by
  have hs := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hmixed
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  have hne : ∃ c ∈ n.primeFactors, c ≠ p := by
    by_cases hp : a = p
    · exact ⟨b, hb, hp ▸ hab.symm⟩
    · exact ⟨a, ha, hp⟩
  rw [← Nat.primeFactorsList_count_eq, List.count_lt_length_iff]
  simpa using hne

private theorem logb_chiefFactorWeight_le_of_exponents_le_three {n : ℕ}
    (he : ∀ p ∈ n.primeFactors, n.factorization p ≤ 3) :
    Real.logb 2 (chiefFactorWeight n) ≤ 4 / 3 * Real.logb 2 n := by
  unfold chiefFactorWeight
  push_cast
  rw [Real.logb_prod _ _ (fun p hp =>
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),
    logb_eq_sum_prime_mass, mul_sum]
  simp only [Real.logb_pow]
  refine sum_le_sum fun p hp => ?_
  have hc : 3 * ((n.factorization p + 1).choose 3) ≤ 4 * n.factorization p := by
    have h := he p hp
    generalize n.factorization p = a at h ⊢
    interval_cases a <;> decide
  have hcR : (3 : ℝ) * ((n.factorization p + 1).choose 3 : ℕ) ≤ 4 * n.factorization p := by
    exact_mod_cast hc
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hcR])
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

private theorem g_odd_three_free_le_at_eleven {q : ℕ} (hq : Odd q) (h₃ : ¬ 3 ∣ q)
    (hqm : q ≤ 2 ^ 11) : g q ≤ 2 ^ 49 := by
  have hlog : Real.logb 2 q ≤ 11 := by
    simpa using
      logb_two_nat_le_of_pow_le (u := 11) (v := 1) (by decide) hq.pos (by simpa using hqm)
  have hR : (g q : ℝ) ≤ (2 : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast]
    by_cases hq₁ : q = 1
    · rw [hq₁, g_one, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    by_cases hpower : IsPrimePow q
    · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff q).mp hpower
      have hp₅ := five_le_prime_dvd_of_odd_of_not_three_dvd hq h₃ hp (dvd_pow_self p he.ne')
      have hL : (58 / 25 : ℝ) ≤ Real.logb 2 p := by
        refine oddOrderLogFiveLower_lt_logb.le.trans ?_
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp₅)
      have hL₂ : (30 / 6 : ℝ) ≤ Real.logb 2 (p : ℝ) ^ 2 := calc
        _ ≤ (58 / 25 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
      exact prime_pow_le_of_exponent hp
        ((prime_pow_cubic_exponent_le hp hqm (by norm_num) hL₂).trans (by norm_num))
    have hn : 2 ≤ q := by have := hq.pos; omega
    let k := q.primeFactorsList.length
    have hpow : 5 ^ k ≤ q := by
      have h := List.pow_length_le_prod q.primeFactorsList 5 fun p hp =>
        five_le_prime_dvd_of_odd_of_not_three_dvd hq h₃
          (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
      exact h.trans_eq (Nat.prod_primeFactorsList hq.pos.ne')
    have hk : k ≤ 4 := by
      by_contra! h
      exact (by decide : ¬ (5 : ℕ) ^ 5 ≤ 2 ^ 11)
        ((Nat.pow_le_pow_right (by decide) h).trans (hpow.trans hqm))
    have hfac : Real.logb 2 k.factorial ≤ 5 := by
      have hpow : k.factorial ≤ 2 ^ 5 := (Nat.factorial_le hk).trans (by decide)
      simpa using
        logb_two_nat_le_of_pow_le (u := 5) (v := 1) (by decide) (Nat.factorial_pos k)
          (by simpa using hpow)
    have hweight : Real.logb 2 (chiefFactorWeight q) ≤ 44 / 3 := by
      refine (logb_chiefFactorWeight_le_of_exponents_le_three (n := q) ?_).trans ?_
      · intro p _
        have h := mixed_prime_exponent_lt_length (p := p) hn hpower
        omega
      · linarith only [hlog]
    have hwpos : (0 : ℝ) < chiefFactorWeight q := by
      exact_mod_cast chiefFactorWeight_pos q
    have hcount := gWith_solvable_le_odd_chief_envelope_log hq
    dsimp only at hcount
    rw [← Real.rpow_logb two_pos (by norm_num) hwpos, ← Real.rpow_add two_pos] at hcount
    rw [g_eq_solvable_of_odd hq]
    refine hcount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    change Real.logb 2 k.factorial + (k : ℝ) * Real.logb 2 q -
      ((k + 1).choose 2 : ℝ) * Real.logb 2 3 + Real.logb 2 (chiefFactorWeight q) ≤ 49
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have htri := mul_le_mul_of_nonneg_left oddOrderLogThreeLower_lt_logb.le
      (Nat.cast_nonneg ((k + 1).choose 2) : (0 : ℝ) ≤ ↑((k + 1).choose 2))
    have hbits : (5 : ℝ) + k * 11 - ((k + 1).choose 2 : ℝ) * oddOrderLogThreeLower + 44 / 3 ≤ 49 := by
      generalize hk' : k = j at hk ⊢
      interval_cases j <;> norm_num [oddOrderLogThreeLower, Nat.choose]
    linarith only [hfac, hweight, hmul, htri, hbits]
  exact_mod_cast hR

private theorem two_mul_fourth_mul_g_odd_le_g_two_pow_add_two {q k : ℕ}
    (hq : Odd q) (h₃ : ¬ 3 ∣ q) (hqk : q ≤ 2 ^ k) (hk : 11 ≤ k) :
    (q ^ 2 + q ^ 4) * g q ≤ g (2 ^ (k + 2)) := by
  have hq₂ : q ^ 2 ≤ 2 ^ (2 * k) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hqk _
  have hcharge : q ^ 2 + q ^ 4 ≤ 2 ^ (2 * k + 1) * q ^ 2 := calc
    _ = (1 + q ^ 2) * q ^ 2 := by ring
    _ ≤ (2 ^ (2 * k) + 2 ^ (2 * k)) * q ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.two_pow_pos _) hq₂)
    _ = _ := by rw [pow_succ' (2 : ℕ) (2 * k), two_mul (2 ^ (2 * k))]
  apply (Nat.mul_le_mul_right _ hcharge).trans
  rw [mul_assoc]
  by_cases hk' : k ≤ 14
  · let B := if k = 11 then 2 ^ 49 else earlyOddBudget k
    have hB : g q ≤ B := by
      unfold B
      split
      · next h => exact g_odd_three_free_le_at_eleven hq h₃ (h ▸ hqk)
      · exact g_odd_le_earlyOddBudget hq hqk hk hk'
    have hcap : 2 ^ (2 * k + 1) * (2 ^ (2 * k) * B) ≤ Higman.higmanLowerBoundEval (k + 2) := by
      dsimp only [B]
      interval_cases k <;> decide +kernel
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq₂ hB)).trans
      (hcap.trans (Higman.higmanLowerBoundEval_le _))
  by_cases hk₁₅ : k = 15
  · subst k
    exact mul_sq_mul_g_le_of_exponent hqk (by decide)
      (g_odd_le_fifteen_budget hq hqk) (by norm_num [higmanExponent])
  by_cases hk₂₆ : k ≤ 26
  · have hcap : 2 ^ (2 * k + 1) *
        (2 ^ (2 * k) * 2 ^ max (middleHigmanBits k) (ternaryDyadicExponent k)) ≤
        Higman.higmanLowerBoundEval (k + 2) := by
      interval_cases k <;> decide +kernel
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq₂ (g_odd_le_middleBits hq hqk (by omega) hk₂₆))).trans
      (hcap.trans (Higman.higmanLowerBoundEval_le _))
  apply mul_sq_mul_g_le_of_exponent hqk (by omega) (g_odd_le_higman_rpow hq hqk (by omega))
  have h₁ := higmanExponent_add_reserve_le_succ (m := k) (by omega)
  have h₂ := higmanExponent_add_reserve_le_succ (m := k + 1) (by omega)
  push_cast at h₂ ⊢
  linarith only [h₁, h₂]

/-- The action budgets for both Sylow groups of order four fit the Higman
lower bound when the odd kernel order is coprime to three. -/
theorem add_sq_fourth_mul_g_odd_le_g_two_pow {q m : ℕ} (hq : Odd q) (h₃ : ¬ 3 ∣ q)
    (hnm : 4 * q ≤ 2 ^ m) (hm : 13 ≤ m) :
    (q ^ 2 + q ^ 4) * g q ≤ g (2 ^ m) := by
  let k := m - 2
  have hk : k + 2 = m := by omega
  have hqk : q ≤ 2 ^ k := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ 2) _ (by decide)
    rw [← pow_add, show 2 + k = m by omega]
    exact hnm
  rw [← hk]
  exact two_mul_fourth_mul_g_odd_le_g_two_pow_add_two hq h₃ hqk (by omega)

end Erdos1160

/-- info: 'Erdos1160.add_sq_fourth_mul_g_odd_le_g_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.add_sq_fourth_mul_g_odd_le_g_two_pow
