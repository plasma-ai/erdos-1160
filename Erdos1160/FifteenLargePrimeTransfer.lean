module

public import Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SeedFourteenPrimeTransferEnvelope
import Mathlib.Algebra.BigOperators.Associated

/-! # A prime larger than its cofactor makes the Sylow action cost trivial -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

theorem transferFactor_le_add_one_of_lt {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    transferFactor p q ≤ q + 1 := by
  unfold transferFactor
  apply Nat.add_le_add_left
  apply max_le (le_refl _)
  apply Finset.prod_le_one
  intro r hr
  have hr' := Nat.prime_of_mem_primeFactors hr
  unfold sylowLinearBound
  apply Finset.sup_le
  intro d hd
  have hrd : r ^ d ≤ q := Nat.le_of_dvd hq ((hr'.pow_dvd_iff_le_factorization hq.ne').mpr
    (Nat.lt_succ_iff.mp (mem_range.mp hd)))
  have hnd : ¬ p ∣ ∏ i ∈ range d, (r ^ d - r ^ i) := by
    apply hp.prime.not_dvd_finsetProd
    intro i hi
    have hlt := Nat.pow_lt_pow_right hr'.one_lt (mem_range.mp hi)
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) ((Nat.sub_le ..).trans_lt (hrd.trans_lt hqp))
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

def largePrimeCheck (p : ℕ) : Bool :=
  if p ≤ 181 then decide p.Prime else decide (p ≤ 32768 ∧ p.Coprime (Nat.factorial 181))

private theorem prime_of_largePrimeCheck {p : ℕ} (h : largePrimeCheck p = true) : p.Prime := by
  unfold largePrimeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    obtain ⟨hhi, hc⟩ := of_decide_eq_true h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hm : p.minFac ≤ 181 := by nlinarith
    have hpm := Nat.minFac_prime (by omega : p ≠ 1)
    exact hpm.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd p) (Nat.dvd_factorial hpm.pos hm))

def largePrimeRowCheck (n p : ℕ) : Bool :=
  let q := n / p
  largePrimeCheck p && decide (0 < q ∧ q < p ∧ q ≤ 181 ∧ p * q = n)

theorem affordable_of_largePrimeRowCheck {n p : ℕ} (h : largePrimeRowCheck n p = true) :
    HasAffordableTransfer 15 n (2 ^ 138) := by
  obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp h
  let q := n / p
  obtain ⟨hq, hqp, hsmall, he⟩ := of_decide_eq_true hc
  have hp' := prime_of_largePrimeCheck hp
  have hn : 0 < n := he ▸ Nat.mul_pos hp'.pos hq
  have hpc := hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp', he ▸ dvd_mul_right p q, hn.ne'⟩, hpc, ?_, Or.inl ⟨by omega, ?_⟩⟩
  · intro d hd hmod
    left
    have hdp := (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1).trans_lt hqp
    change d % p = 1 % p at hmod
    exact (Nat.mod_eq_of_lt hdp).symm.trans (hmod.trans (Nat.mod_eq_of_lt hp'.one_lt))
  · change transferFactor p q * precedingCap q ≤ 2 ^ 138
    have hq' : q ≤ 181 := hsmall
    have hcap : precedingCap q = 1688921252814511 := by
      simp [precedingCap, SeedFourteen.precedingCofactorCap, show q ≠ 4096 by omega,
        show q ≠ 1024 by omega, show q < 2048 by omega]
    rw [hcap]
    exact (Nat.mul_le_mul_right _ ((transferFactor_le_add_one_of_lt hp' hq hqp).trans
      (Nat.add_le_add_right hq' 1))).trans (by decide +kernel)

end Erdos1160.FiniteRange
