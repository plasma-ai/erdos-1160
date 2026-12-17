module

public import Erdos1160.FifteenSupportSmallDivisors
import all Erdos1160.FifteenSupportSmallDivisors
import all Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenLargePrimeTransfer
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SolvableChiefCostCertificate

/-! # Arithmetic support certificates for bounded dyadic intervals -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange.DyadicSieve

/-- The certificates for a table hold at every recursion depth. -/
def ValidChiefTable (table : List (ℕ × ℕ)) : Prop :=
  ∀ q z, table.lookup q = some z → SeedThirteen.ChiefCostBound q z

def fitsChief (table : List (ℕ × ℕ)) (q factor cap : ℕ) : Bool :=
  (table.lookup q).any fun z => decide (factor * z ≤ cap)

private theorem fitsChief_sound {table : List (ℕ × ℕ)} (ht : ValidChiefTable table)
    {q factor cap : ℕ} (h : fitsChief table q factor cap = true) (m : ℕ) :
    factor * solvableCost m q ≤ cap := by
  unfold fitsChief at h
  cases he : table.lookup q with
  | none => simp [he] at h
  | some z =>
    apply (Nat.mul_le_mul_left _ (ht q z he m)).trans
    simpa only [he, Option.any_some, decide_eq_true_eq] using h

/-- A prime divisor at most 512 detects every composite through the end of the eighteenth interval. -/
def primeCheck (p : ℕ) : Bool :=
  if p ≤ 512 then decide p.Prime else decide (p ≤ 262144 ∧ p.Coprime (Nat.factorial 512))

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    obtain ⟨hhi, hc⟩ := of_decide_eq_true h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hm : p.minFac ≤ 512 := by nlinarith
    have hpm := Nat.minFac_prime (by omega : p ≠ 1)
    exact hpm.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd p) (Nat.dvd_factorial hpm.pos hm))

def largePrimeCheck (n p cap : ℕ) : Bool :=
  let q := n / p
  primeCheck p && decide (0 < q ∧ q < p ∧ q < 8192 ∧ p * q = n ∧ (q + 1) * precedingCap q ≤ cap)

private theorem affordable_of_largePrimeCheck {m n p cap : ℕ} (h : largePrimeCheck n p cap = true) :
    HasAffordableTransfer m n cap := by
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq, hqp, hsmall, he, hc⟩ := of_decide_eq_true h
  let q := n / p
  have hp' := primeCheck_sound hp
  have hn : 0 < n := he ▸ Nat.mul_pos hp'.pos hq
  have hpc := hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp', he ▸ dvd_mul_right p q, hn.ne'⟩, hpc, ?_,
    Or.inl ⟨hsmall, (Nat.mul_le_mul_right _ (transferFactor_le_add_one_of_lt hp' hq hqp)).trans hc⟩⟩
  intro d hd hmod
  left
  have hdp := (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1).trans_lt hqp
  change d % p = 1 % p at hmod
  exact (Nat.mod_eq_of_lt hdp).symm.trans (hmod.trans (Nat.mod_eq_of_lt hp'.one_lt))

noncomputable def transferCheck (table : List (ℕ × ℕ)) (n p cap : ℕ) : Bool :=
  let q := n / p
  let factor := factorCost p q
  decide (p.Coprime q ∧
    (∀ d ∈ smallDivisors q, d ≡ 1 [MOD p] → d = 1 ∨ (p * (q / d)).Coprime (p - 1)) ∧
    ((q < 8192 ∧ factor * precedingCap q ≤ cap) ∨
      (ternaryBound q).any (fun t => decide (factor * t ≤ cap)) = true ∨
      (smallSimpleTest q ∧ fitsChief table q factor cap = true)))

private theorem affordable_of_transferCheck {table : List (ℕ × ℕ)} (ht : ValidChiefTable table)
    {m n p cap : ℕ} (hp : p ∈ n.primeFactors) (h : transferCheck table n p cap = true) :
    HasAffordableTransfer m n cap := by
  obtain ⟨hc, hd, hz⟩ := of_decide_eq_true h
  refine ⟨p, hp, hc, ?_, ?_⟩
  · simpa only [smallDivisors_eq, SeedThirteen.socleFactoredDivisors_eq] using hd
  have hf := factorCost_eq (Nat.prime_of_mem_primeFactors hp) (n / p)
  rcases hz with hz | hz | ⟨hs, hz⟩
  · exact Or.inl (hf ▸ hz)
  · exact Or.inr (Or.inr (hf ▸ hz))
  · exact Or.inr (Or.inl ⟨not_remaining_of_divisor_checks ((smallSimpleTest_iff _).1 hs),
      hf ▸ fitsChief_sound ht hz m⟩)

noncomputable def rowCheck (table : List (ℕ × ℕ)) (n p cap : ℕ) : Bool :=
  match ternaryBound n with
  | some t => decide (t ≤ cap)
  | none =>
    if n / p < p then largePrimeCheck n p cap
    else if p = 1 then decide (smallSimpleTest n ∧ fitsChief table n 1 cap = true)
    else decide (p ∈ n.primeFactorsList) && transferCheck table n p cap

theorem remainder_eq_zero_of_rowCheck {table : List (ℕ × ℕ)} (ht : ValidChiefTable table)
    {n p cap : ℕ} (h : rowCheck table n p cap = true) (m : ℕ) : remainder m cap n = 0 := by
  cases he : ternaryBound n with
  | some t =>
    simp only [rowCheck, he, decide_eq_true_eq] at h
    exact (show remainder m cap n = t - cap by simp only [remainder, he]).trans (Nat.sub_eq_zero_of_le h)
  | none =>
    simp only [rowCheck, he] at h
    simp only [remainder, he]
    split at h
    · exact ite_eq_left (affordable_of_largePrimeCheck h)
    split at h
    · obtain ⟨hs, hz⟩ := of_decide_eq_true h
      have hc : solvableCost m n ≤ cap := by simpa only [one_mul] using fitsChief_sound ht hz m
      rw [ite_eq_right (not_lt_of_ge hc), ite_eq_right (not_remaining_of_divisor_checks ((smallSimpleTest_iff _).1 hs))]
      simp
    · obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp h
      have hm := Nat.mem_primeFactors.mpr (Nat.mem_primeFactorsList'.mp (of_decide_eq_true hp))
      exact ite_eq_left (affordable_of_transferCheck ht hm hc)

noncomputable def blockCheck (table : List (ℕ × ℕ)) (remaining : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => (if p = 0 then remaining.contains n else rowCheck table n p cap) &&
      blockCheck table remaining cap (n + 1) ps

theorem blockCheck_sound {table : List (ℕ × ℕ)} (ht : ValidChiefTable table) {remaining ps : List ℕ}
    {cap start n : ℕ} (hc : blockCheck table remaining cap start ps = true)
    (hl : start ≤ n) (hu : n < start + ps.length) (hs : n ∉ remaining.toFinset) (m : ℕ) :
    remainder m cap n = 0 := by
  induction ps generalizing start with
  | nil => simp at hu; omega
  | cons p ps ih =>
    obtain ⟨h, htail⟩ := Bool.and_eq_true_iff.mp hc
    simp only [List.length_cons] at hu
    by_cases he : start = n
    · subst start
      by_cases hp : p = 0
      · exact (hs (List.mem_toFinset.mpr (by simpa [hp] using h))).elim
      · exact remainder_eq_zero_of_rowCheck ht (by simpa only [ite_eq_right hp] using h : rowCheck table n p cap = true) m
    · exact ih htail (by omega) (by omega)

end Erdos1160.FiniteRange.DyadicSieve
