module

public import Erdos1160.CumulativeFourteenPrimeResidual
import all Erdos1160.CumulativeFourteenPrimeResidual
import all Erdos1160.CumulativeElevenUpperHalfRegular

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

def smallPrimeCheck (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else decide (p ≤ 16384 ∧ p.Coprime (Nat.factorial 128))

theorem prime_of_smallPrimeCheck {p : ℕ} (hp : smallPrimeCheck p = true) : p.Prime := by
  unfold smallPrimeCheck at hp
  split at hp
  · exact of_decide_eq_true hp
  · rename_i hlo
    obtain ⟨hhi, hc⟩ := of_decide_eq_true hp
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hm : p.minFac ≤ 128 := by nlinarith
    have hp' := Nat.minFac_prime (by omega : p ≠ 1)
    have hdiv := Nat.dvd_factorial hp'.pos hm
    have hone := Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd p) hdiv
    exact hp'.ne_one hone

def primeRowCheck (n p : ℕ) : Bool :=
  let m := n / p
  decide (m < 2048 ∧ m ≠ 1024) && decide (n = p * m ∧ smallPrimeCheck p = true ∧ 0 < m ∧ p.Coprime m ∧
    (List.range (m / p)).all (fun i => !(decide (((i + 1) * p + 1) ∣ m))) = true)

def primeRowsCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => (p == 0 || primeRowCheck n p) && primeRowsCheck (n + 1) ps

theorem primeRowsCheck_append (n : ℕ) (xs ys : List ℕ) :
    primeRowsCheck n (xs ++ ys) = (primeRowsCheck n xs && primeRowsCheck (n + xs.length) ys) := by
  induction xs generalizing n with
  | nil => simp [primeRowsCheck]
  | cons p xs ih => simp [primeRowsCheck, ih, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem primeRowsCheck_zero_of_residual {ps : List ℕ} {n i : ℕ}
    (hc : primeRowsCheck n ps = true) (hr : n + i ∈ residual) :
    ps[i]?.getD 0 = 0 := by
  induction ps generalizing n i with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := Bool.and_eq_true_iff.mp hc
    cases i with
    | succ i => exact ih hps (by simpa [Nat.add_assoc, Nat.add_comm 1] using hr)
    | zero =>
      simp only [Nat.add_zero] at hr
      change p = 0
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · simpa using h
      · obtain ⟨hupper, hnone⟩ := Finset.mem_filter.mp hr
        have hn : n ≠ 0 := by
          have hl := (Finset.mem_Ico.mp hupper).1
          omega
        obtain ⟨ha, hcert⟩ := Bool.and_eq_true_iff.mp h
        have he := of_decide_eq_true hcert
        have hcert' : SylowPrimeCertificate n p :=
          ⟨he.1, prime_of_smallPrimeCheck he.2.1, he.2.2⟩
        have hd : p ∣ n := ⟨n / p, hcert'.1⟩
        have hmem := (Nat.mem_primeFactorsList hn).2 ⟨hcert'.2.1, hd⟩
        have hnone' : regularPrime n = none := Option.isNone_iff_eq_none.mp hnone
        exact False.elim ((List.find?_eq_none.mp hnone' p (List.mem_reverse.mpr hmem))
          (Bool.and_eq_true_iff.mpr ⟨ha, decide_eq_true hcert'⟩))

noncomputable def primeRowsRetained : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | n, p :: ps => if p = 0 then insert n (primeRowsRetained (n + 1) ps) else
      primeRowsRetained (n + 1) ps

theorem mem_primeRowsRetained_of_check {ps : List ℕ} {n m : ℕ}
    (hc : primeRowsCheck n ps = true) (hr : m ∈ residual)
    (hlo : n ≤ m) (hhi : m < n + ps.length) : m ∈ primeRowsRetained n ps := by
  induction ps generalizing n with
  | nil => simp at hhi; omega
  | cons p ps ih =>
    simp only [List.length_cons] at hhi
    obtain ⟨_, hps⟩ := Bool.and_eq_true_iff.mp hc
    by_cases he : m = n
    · subst m
      have hz := primeRowsCheck_zero_of_residual (i := 0) hc (by simpa using hr)
      have hp : p = 0 := hz
      simp [primeRowsRetained, hp]
    · have hmem := ih hps (by omega) (by omega)
      by_cases hp : p = 0 <;> simp [primeRowsRetained, hp, hmem]

end Erdos1160.SeedFourteen
