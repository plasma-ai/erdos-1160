module

public import Erdos1160.ChiefFactorWeight
public import Erdos1160.SolvableChiefFactorRecurrence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum

/-!
# A chief-factor count for odd orders

At each step the quotient loses at least one prime factor and its order
drops by at least a factor of three. The remaining prime multiplicity bounds
the number of choices of chief-factor order.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem card_prime_power_divisors_le (n : ℕ) :
    (n.divisors.filter IsPrimePow).card ≤ n.primeFactorsList.length := by
  classical
  let D := n.divisors.filter IsPrimePow
  let S := n.primeFactors.sigma (fun p => Icc 1 (n.factorization p))
  let f (d : ℕ) : Sigma (fun _ : ℕ => ℕ) := ⟨d.minFac, d.factorization d.minFac⟩
  have hmap : Set.MapsTo f (D : Set ℕ) S := by
    intro d hd
    obtain ⟨hdiv, hd⟩ := mem_filter.mp hd
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hdiv
    have hp := Nat.minFac_prime hd.ne_one
    have hf := hp.factorization_pos_of_dvd hd.ne_zero (Nat.minFac_dvd d)
    have hle := (Nat.factorization_le_iff_dvd hd.ne_zero hn).mpr hdvd d.minFac
    exact mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, (Nat.minFac_dvd d).trans hdvd, hn⟩,
      mem_Icc.mpr ⟨hf, hle⟩⟩
  have hinj : (D : Set ℕ).InjOn f := by
    intro d hd e he hf
    have hp := (mem_filter.mp hd).2.minFac_pow_factorization_eq
    have hq := (mem_filter.mp he).2.minFac_pow_factorization_eq
    exact hp.symm.trans ((congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.1 ^ x.2) hf).trans hq)
  calc
    _ ≤ S.card := card_le_card_of_injOn f hmap hinj
    _ = ∑ p ∈ n.primeFactors, n.factorization p := by
      simp [S, card_sigma]
    _ = _ := by
      simpa only [Nat.toFinset_factors, Nat.primeFactorsList_count_eq] using
        (List.sum_toFinset_count_eq_length n.primeFactorsList)

private theorem three_le_prime_of_dvd_odd {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hd : p ∣ n) :
    3 ≤ p := by
  have htwo := hp.two_le
  have hne : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hd)
  omega

private theorem three_pow_prime_multiplicity_le {n : ℕ} (hn : Odd n) :
    3 ^ n.primeFactorsList.length ≤ n := by
  have h := List.pow_length_le_prod n.primeFactorsList 3 (fun p hp =>
    three_le_prime_of_dvd_odd (Nat.prime_of_mem_primeFactorsList hp) hn
      (Nat.dvd_of_mem_primeFactorsList hp))
  exact h.trans_eq (Nat.prod_primeFactorsList hn.pos.ne')

private def oddChiefQuotientProduct (n k : ℕ) : ℕ :=
  ∏ i ∈ range k, n / 3 ^ (i + 1)

private theorem oddChiefQuotientProduct_step {n q k l : ℕ} (hn : Odd n) (hq : q ≤ n / 3)
    (hkl : k + 1 ≤ l) (hl : l ≤ n.primeFactorsList.length) :
    q * oddChiefQuotientProduct q k ≤ oddChiefQuotientProduct n l := by
  have hpos : ∀ i ∈ range l, 1 ≤ n / 3 ^ (i + 1) := by
    intro i hi
    exact Nat.div_pos ((Nat.pow_le_pow_right (by decide : 0 < 3)
      (Nat.succ_le_of_lt (mem_range.mp hi) |>.trans hl)).trans (three_pow_prime_multiplicity_le hn))
      (by positivity)
  calc
    _ ≤ (n / 3) * ∏ i ∈ range k, n / 3 ^ (i + 2) := by
      refine Nat.mul_le_mul hq (prod_le_prod fun i _ => ?_)
      exact (Nat.div_le_div_right hq).trans_eq (by rw [Nat.div_div_eq_div_mul, ← pow_succ'])
    _ = oddChiefQuotientProduct n (k + 1) := by
      rw [oddChiefQuotientProduct, prod_range_succ']
      simp only [zero_add, pow_one, mul_comm]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (range_mono hkl) fun i hi _ => hpos i hi

/-- The solvable odd-order count uses one triangular relator weight per prime,
at most a factorial of chief-factor choices, and a shrinking product of quotient orders. -/
theorem gWith_solvable_le_odd_chief_envelope {n : ℕ} (hn : Odd n) :
    gWith (fun G => Group.IsSolvable G) n ≤
      n.primeFactorsList.length.factorial *
        (∏ i ∈ range n.primeFactorsList.length, n / 3 ^ (i + 1)) * chiefFactorWeight n := by
  change _ ≤ n.primeFactorsList.length.factorial *
    oddChiefQuotientProduct n n.primeFactorsList.length * chiefFactorWeight n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn₁ : 1 < n
    · let k := n.primeFactorsList.length
      let D := n.divisors.filter IsPrimePow
      let B := (k - 1).factorial * oddChiefQuotientProduct n k * chiefFactorWeight n
      have hbranch (d : ℕ) (hd : d ∈ D) :
          gWith (fun Q => Group.IsSolvable Q) (n / d) *
            ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) ≤ B := by
        obtain ⟨hdvd, hpow⟩ := mem_filter.mp hd
        have hdn := Nat.dvd_of_mem_divisors hdvd
        let q := n / d
        let p := d.minFac
        let r := d.factorization p
        have hprod : d * q = n := Nat.mul_div_cancel' hdn
        have hq : q ≠ 0 := by intro h; simp [h] at hprod; omega
        have hqodd := (Nat.odd_mul.mp (hprod.symm ▸ hn)).2
        have hd₀ := hpow.ne_zero
        have hd₁ := hpow.ne_one
        have hq_lt : q < n := Nat.div_lt_self hn.pos (by omega)
        have hp : p.Prime := Nat.minFac_prime hpow.ne_one
        have hr : 0 < r := hp.factorization_pos_of_dvd hpow.ne_zero (Nat.minFac_dvd d)
        have hpow' : p ^ r = d := hpow.minFac_pow_factorization_eq
        have hthree : 3 ≤ d := (three_le_prime_of_dvd_odd hp hn ((Nat.minFac_dvd d).trans hdn)).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hpow.ne_zero) (Nat.minFac_dvd d))
        have hlength := (Nat.perm_primeFactorsList_mul hpow.ne_zero hq).length_eq
        rw [← hpow', hp.primeFactorsList_pow, List.length_append, List.length_replicate, hpow', hprod] at hlength
        have hk : q.primeFactorsList.length + 1 ≤ k := by dsimp [k]; omega
        have hfact : q.primeFactorsList.length.factorial ≤ (k - 1).factorial :=
          Nat.factorial_le (by omega)
        have hquot := oddChiefQuotientProduct_step hn (Nat.div_le_div_left hthree (by decide)) hk (le_refl k)
        have hweight := chiefFactorWeight_prime_pow_mul_le hp hr hq
        rw [pow_mul, hpow', hprod] at hweight
        calc
          _ ≤ (q.primeFactorsList.length.factorial * oddChiefQuotientProduct q q.primeFactorsList.length *
              chiefFactorWeight q) * (q * d ^ (q.factorization p + 1).choose 2) :=
            Nat.mul_le_mul_right _ (ih q hq_lt hqodd)
          _ = q.primeFactorsList.length.factorial * (q * oddChiefQuotientProduct q q.primeFactorsList.length) *
              (d ^ (q.factorization p + 1).choose 2 * chiefFactorWeight q) := by ring
          _ ≤ B := Nat.mul_le_mul (Nat.mul_le_mul hfact hquot) hweight
      have hk : 0 < k := by
        by_contra! h
        have he : n.primeFactorsList = [] := List.length_eq_zero_iff.mp (by change k = 0; omega)
        have hprod := Nat.prod_primeFactorsList hn.pos.ne'
        simp [he] at hprod
        omega
      have hfactorial : k * (k - 1).factorial = k.factorial := by
        conv_rhs => rw [← Nat.sub_add_cancel hk]
        rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
      calc
        _ ≤ ∑ d ∈ D, gWith (fun Q => Group.IsSolvable Q) (n / d) *
            ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) :=
          gWith_solvable_le_sum_chief_factors n hn₁
        _ ≤ ∑ _d ∈ D, B := sum_le_sum hbranch
        _ = D.card * B := by simp
        _ ≤ k * B := Nat.mul_le_mul_right _ (card_prime_power_divisors_le n)
        _ = _ := by
          simp only [B, ← Nat.mul_assoc, hfactorial]
          rfl
    · have he : n = 1 := by have := hn.pos; omega
      subst n
      have h := g_eq_solvable_add_nonsolvable 1
      rw [g_one] at h
      simpa [chiefFactorWeight, oddChiefQuotientProduct] using
        (show gWith (fun G => Group.IsSolvable G) 1 ≤ 1 by omega)

/-- In logarithmic form the decrease in quotient orders subtracts a triangular
multiple of the logarithm of three. -/
theorem gWith_solvable_le_odd_chief_envelope_log {n : ℕ} (hn : Odd n) :
    let k := n.primeFactorsList.length
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 k.factorial + k * Real.logb 2 n -
        (k + 1).choose 2 * Real.logb 2 3) * chiefFactorWeight n := by
  let k := n.primeFactorsList.length
  have hsum : ∑ i ∈ range k, (i + 1) = (k + 1).choose 2 := by
    cases k with
    | zero => simp
    | succ j => simpa only [Nat.choose_one_right] using Nat.sum_range_add_choose j 1
  have hprod : ((oddChiefQuotientProduct n k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / 3 ^ (k + 1).choose 2 := by
    unfold oddChiefQuotientProduct
    push_cast
    calc
      _ ≤ ∏ i ∈ range k, (n : ℝ) / 3 ^ (i + 1) := by
        exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            (Nat.cast_div_le (α := ℝ) (m := n) (n := 3 ^ (i + 1))))
      _ = _ := by rw [prod_div_distrib, prod_const, card_range, prod_pow_eq_pow_sum, hsum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  let A := (k.factorial : ℝ) * (n : ℝ) ^ k / (3 : ℝ) ^ (k + 1).choose 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog : Real.logb 2 A = Real.logb 2 k.factorial + k * Real.logb 2 n -
      (k + 1).choose 2 * Real.logb 2 3 := by
    dsimp [A]
    rw [Real.logb_div (mul_ne_zero hfac.ne' (pow_ne_zero _ hnR)) (by positivity),
      Real.logb_mul hfac.ne' (pow_ne_zero _ hnR), Real.logb_pow, Real.logb_pow]
  change _ ≤ (2 : ℝ) ^ (_ + _ - _) * _
  calc
    _ ≤ (k.factorial : ℝ) * oddChiefQuotientProduct n k * chiefFactorWeight n := by
      exact_mod_cast gWith_solvable_le_odd_chief_envelope hn
    _ ≤ A * chiefFactorWeight n := by
      dsimp [A]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hfac.le) (by positivity)
    _ = _ := by rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) hA]

private theorem cast_succ_choose_three (a : ℕ) :
    ((a + 1).choose 3 : ℝ) = (a * ((a : ℝ) ^ 2 - 1)) / 6 := by
  cases a with
  | zero => norm_num [Nat.choose]
  | succ a =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (a + 2) 3
    have hNat : a * (a + 1) * (a + 2) = 6 * (a + 2).choose 3 := by
      simpa only [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ,
        Nat.descFactorial_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_right, Nat.sub_zero,
        mul_one, ← mul_assoc, show a + 2 - 1 = a + 1 by omega] using h
    have hR : (a : ℝ) * (a + 1) * (a + 2) = 6 * ((a + 2).choose 3 : ℝ) := by
      exact_mod_cast hNat
    push_cast
    linarith only [show (a : ℝ) * (a + 1) * (a + 2) =
      (a + 1) * (((a + 1) : ℝ) ^ 2 - 1) by ring, hR]

/-- The triangular weights for primes other than three are bounded by the
cofactor logarithm and an upper bound for its total prime multiplicity. -/
theorem logb_chiefFactorWeight_le {n b : ℕ}
    (hb : (ordCompl[3] n).primeFactorsList.length ≤ b) :
    Real.logb 2 (chiefFactorWeight n) ≤
      ((n.factorization 3 + 1).choose 3 : ℝ) * Real.logb 2 3 +
        ((b : ℝ) ^ 2 - 1) / 6 * Real.logb 2 (ordCompl[3] n : ℕ) := by
  classical
  let f (p : ℕ) : ℝ := ((n.factorization p + 1).choose 3 : ℝ) * Real.logb 2 p
  let s := n.primeFactors.erase 3
  have hlog : Real.logb 2 (chiefFactorWeight n) = ∑ p ∈ n.primeFactors, f p := by
    unfold chiefFactorWeight
    push_cast
    rw [Real.logb_prod _ _ (fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    simp only [f, Real.logb_pow]
  have hsplit : ∑ p ∈ n.primeFactors, f p = f 3 + ∑ p ∈ s, f p := by
    by_cases h : 3 ∈ n.primeFactors
    · exact (add_sum_erase _ _ h).symm
    · have hz : n.factorization 3 = 0 := Finsupp.notMem_support_iff.mp h
      simp [s, f, hz, erase_eq_of_notMem h, Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  have hmass : Real.logb 2 (ordCompl[3] n : ℕ) =
      ∑ p ∈ s, (n.factorization p : ℝ) * Real.logb 2 p := by
    rw [Real.logb_nat_eq_sum_factorization, Nat.factorization_ordCompl, Finsupp.sum, Finsupp.support_erase]
    exact sum_congr rfl fun p hp => by rw [Finsupp.erase_ne (ne_of_mem_erase hp)]
  rw [hlog, hsplit, hmass, mul_sum]
  apply add_le_add_right
  refine sum_le_sum fun p hp => ?_
  have hp3 : p ≠ 3 := ne_of_mem_erase hp
  have hprime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have he : n.factorization p ≤ b := by
    have hc := List.count_le_length (a := p) (l := (ordCompl[3] n).primeFactorsList)
    rw [Nat.primeFactorsList_count_eq, Nat.factorization_ordCompl, Finsupp.erase_ne hp3] at hc
    exact hc.trans hb
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hw : 0 ≤ (n.factorization p : ℝ) * Real.logb 2 p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hp₁)
  have heR : (n.factorization p : ℝ) ≤ b := by exact_mod_cast he
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (n.factorization p)) heR 2
  have hcoef : ((n.factorization p : ℝ) ^ 2 - 1) / 6 ≤ ((b : ℝ) ^ 2 - 1) / 6 := by linarith
  calc
    f p = ((n.factorization p : ℝ) ^ 2 - 1) / 6 *
        ((n.factorization p : ℝ) * Real.logb 2 p) := by
      rw [show f p = ((n.factorization p + 1).choose 3 : ℝ) * Real.logb 2 p from rfl,
        cast_succ_choose_three]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hw

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_odd_chief_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_odd_chief_envelope

/-- info: 'Erdos1160.gWith_solvable_le_odd_chief_envelope_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_odd_chief_envelope_log

/-- info: 'Erdos1160.logb_chiefFactorWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.logb_chiefFactorWeight_le
