module

public import Erdos1160.SolvableChiefFactorRecurrence
import all Erdos1160.OddOrderChiefEnvelope
import Erdos1160.PrimeGroupCode

/-! # Solvable group counts for orders with at most five prime factors -/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private def shortChiefBound (k n : ℕ) : ℕ :=
  if k ≤ 4 then k.factorial * n ^ (k - 1) else 20 * n ^ 5

private theorem short_chief_bound {n : ℕ} (hn : 0 < n) (hk : n.primeFactorsList.length ≤ 5) :
    gWith (fun G => Group.IsSolvable G) n ≤ shortChiefBound n.primeFactorsList.length n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let k := n.primeFactorsList.length
    change gWith _ n ≤ shortChiefBound k n
    by_cases hone : n = 1
    · subst n
      have h := g_eq_solvable_add_nonsolvable 1
      rw [g_one] at h
      simpa [shortChiefBound, k] using (show gWith (fun G => Group.IsSolvable G) 1 ≤ 1 by omega)
    by_cases hpow : IsPrimePow n
    · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
      have : Fact p.Prime := ⟨hp⟩
      have hke : k = e := by simp [k, hp.primeFactorsList_pow]
      rw [hke]
      have he5 : e ≤ 5 := hke ▸ hk
      have hcode := PrimePresentation.g_prime_pow_le (p := p) (n := e)
      have hle := g_eq_solvable_add_nonsolvable (p ^ e)
      refine (show gWith (fun G => Group.IsSolvable G) (p ^ e) ≤ g (p ^ e) by omega).trans
        (hcode.trans ?_)
      have hec : (e + 1).choose 3 ≤ e * (e - 1) := by interval_cases e <;> decide
      have h := Nat.pow_le_pow_right hp.pos hec
      rw [pow_mul] at h
      apply h.trans
      by_cases he4 : e ≤ 4
      · simpa [shortChiefBound, he4] using Nat.le_mul_of_pos_left ((p ^ e) ^ (e - 1)) (Nat.factorial_pos e)
      · have heq : e = 5 := by omega
        rw [heq]
        simp only [shortChiefBound, show ¬ 5 ≤ 4 by decide, ite_false, Nat.reduceSub]
        exact (Nat.pow_le_pow_right (pow_pos hp.pos 5) (by decide : 4 ≤ 5)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
    have hn' : 1 < n := by omega
    have hkpos : 0 < k := by
      by_contra! hz
      have hnil : n.primeFactorsList = [] := List.length_eq_zero_iff.mp (by change k = 0; omega)
      have := Nat.prod_primeFactorsList hn.ne'
      simp [hnil] at this
      omega
    let D := n.divisors.filter IsPrimePow
    let B := if k ≤ 4 then (k - 1).factorial * n ^ (k - 1) else 4 * n ^ 5
    have hbranch (d : ℕ) (hd : d ∈ D) :
        gWith (fun G => Group.IsSolvable G) (n / d) *
          ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) ≤ B := by
      obtain ⟨hdvd, hdp⟩ := mem_filter.mp hd
      let q := n / d
      let p := d.minFac
      let r := d.factorization p
      let t := q.factorization p
      let j := q.primeFactorsList.length
      have hprod : d * q = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdvd)
      have hq : 0 < q := Nat.pos_of_ne_zero fun hz => by simp [hz] at hprod; omega
      have hp : p.Prime := Nat.minFac_prime hdp.ne_one
      have hr : 0 < r := hp.factorization_pos_of_dvd hdp.ne_zero (Nat.minFac_dvd d)
      have hpr : p ^ r = d := hdp.minFac_pow_factorization_eq
      have hlen : k = r + j := by
        have h := (Nat.perm_primeFactorsList_mul hdp.ne_zero hq.ne').length_eq
        rw [← hpr, hp.primeFactorsList_pow, List.length_append, List.length_replicate, hpr, hprod] at h
        exact h
      have hj : 0 < j := by
        by_contra! hz
        have hnil : q.primeFactorsList = [] := List.length_eq_zero_iff.mp (by change j = 0; omega)
        have he := Nat.prod_primeFactorsList hq.ne'
        simp [hnil] at he
        exact hpow (by simpa [← hprod, ← he] using hdp)
      have ht : t < j := by
        have hex := hpow
        obtain ⟨a, ha, b, hb, hab⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn').mp hex
        have hne : ∃ c ∈ n.primeFactors, c ≠ p := by
          by_cases he : a = p
          · exact ⟨b, hb, he ▸ hab.symm⟩
          · exact ⟨a, ha, he⟩
        have hlt : n.factorization p < k := by
          rw [← Nat.primeFactorsList_count_eq, List.count_lt_length_iff]
          simpa using hne
        rw [← hprod, Nat.factorization_mul hdp.ne_zero hq.ne', Finsupp.add_apply] at hlt
        change r + t < k at hlt
        omega
      have hqsmall : q < n := Nat.div_lt_self hn (by have := hdp.ne_one; have := hdp.ne_zero; omega)
      have hj4 : j ≤ 4 := by change k ≤ 5 at hk; omega
      have hrec := ih q hqsmall hq (by change j ≤ 5; omega)
      change gWith _ q ≤ shortChiefBound j q at hrec
      simp only [shortChiefBound, hj4, ite_true] at hrec
      change gWith _ q * (q * d ^ (t + 1).choose 2) ≤ B
      have hstep : gWith (fun G => Group.IsSolvable G) q * (q * d ^ (t + 1).choose 2) ≤
          j.factorial * (q ^ j * d ^ (t + 1).choose 2) := by
        calc
          _ ≤ (j.factorial * q ^ (j - 1)) * (q * d ^ (t + 1).choose 2) := Nat.mul_le_mul_right _ hrec
          _ = _ := by rw [show j = (j - 1) + 1 from by omega, pow_succ]; simp; ring
      apply hstep.trans
      by_cases hk4 : k ≤ 4
      · have hjk : j ≤ k - 1 := by omega
        have hc : (t + 1).choose 2 ≤ k - 1 := by
          interval_cases k <;> interval_cases j <;> interval_cases t <;> decide
        have hb := Nat.mul_le_mul (Nat.pow_le_pow_right hq hjk)
          (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hdp.ne_zero) hc)
        rw [← mul_pow, Nat.mul_comm q d, hprod] at hb
        simpa [B, hk4] using Nat.mul_le_mul (Nat.factorial_le hjk) hb
      · have hk5 : k = 5 := by change k ≤ 5 at hk; omega
        simp only [B, hk4, ite_false]
        have hjfac : j.factorial ≤ 24 := (Nat.factorial_le hj4).trans (by decide)
        by_cases ht3 : t = 3
        · have hj' : j = 4 := by omega
          have hr' : r = 1 := by omega
          have hd' : d = p := by simpa [hr'] using hpr.symm
          have hdvd : p ^ 3 ∣ q := by simpa [← ht3, t] using Nat.ordProj_dvd q p
          obtain ⟨s, hs⟩ := hdvd
          have hs2 : 2 ≤ s := by
            by_contra! h
            have hspos : 0 < s := Nat.pos_of_ne_zero fun hz => hq.ne' (by simpa [hz] using hs)
            have he : s = 1 := by omega
            have hq' : q = p ^ 3 := by simpa [he] using hs
            have := hp.primeFactorsList_pow 3
            simp [j, hq', this] at hj'
          have h6 : 6 * p ≤ q := by
            have hp2 := hp.two_le
            rw [hs]
            calc
              6 * p ≤ (2 * 2 * 2) * p := by omega
              _ ≤ s * p * p * p := by gcongr
              _ = _ := by ring
          rw [ht3, hj', hd', ← hprod, hd']
          norm_num [Nat.choose]
          convert Nat.mul_le_mul_right (4 * p ^ 5 * q ^ 4) h6 using 1 <;> ring
        · have hc : (t + 1).choose 2 ≤ 4 := by
            have htt : t ≤ 2 := by omega
            interval_cases t <;> decide
          have hb := Nat.mul_le_mul (Nat.pow_le_pow_right hq hj4)
            (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hdp.ne_zero) hc)
          rw [← mul_pow, Nat.mul_comm q d, hprod] at hb
          have h6 : 6 ≤ n := by
            by_contra! h
            change n.primeFactorsList.length = 5 at hk5
            have hshort : ∀ x ∈ range 6, x.primeFactorsList.length ≠ 5 := by decide +kernel
            exact hshort n (mem_range.mpr h) hk5
          exact (Nat.mul_le_mul hjfac hb).trans (by nlinarith only [Nat.mul_le_mul_right (4 * n ^ 4) h6])
    calc
      _ ≤ ∑ d ∈ D, gWith (fun G => Group.IsSolvable G) (n / d) *
          ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) :=
        gWith_solvable_le_sum_chief_factors n hn'
      _ ≤ ∑ _d ∈ D, B := sum_le_sum hbranch
      _ = D.card * B := by simp
      _ ≤ k * B := Nat.mul_le_mul_right _ (card_prime_power_divisors_le n)
      _ = _ := by
        by_cases hk4 : k ≤ 4
        · have hfac : k * (k - 1).factorial = k.factorial := by
            conv_rhs => rw [← Nat.sub_add_cancel hkpos]
            rw [Nat.factorial_succ, Nat.sub_add_cancel hkpos]
          simp [B, shortChiefBound, hk4, ← Nat.mul_assoc, hfac]
        · have hk5 : k = 5 := by change k ≤ 5 at hk; omega
          simp [B, shortChiefBound, hk5, ← Nat.mul_assoc]

/-- The solvable contribution at every positive order of prime multiplicity five. -/
theorem gWith_solvable_le_of_factor_length_five {n : ℕ} (hn : 0 < n)
    (hk : n.primeFactorsList.length = 5) :
    gWith (fun G => Group.IsSolvable G) n ≤ 20 * n ^ 5 := by
  simpa [shortChiefBound, hk] using short_chief_bound hn hk.le

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_of_factor_length_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_of_factor_length_five
