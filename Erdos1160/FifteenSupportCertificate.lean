module

public import Erdos1160.FifteenChiefCaps
public import Erdos1160.FifteenLargePrimeTransfer
public import Erdos1160.UpperHalfCumulativeCarry
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.SeedThirteenPrimeSocleDivisors

/-! # Arithmetic certificates for the exponent-fifteen remainder -/

@[expose] public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.FiniteRange

def linearFactor (p r a : ℕ) : ℕ :=
  (range (a + 1)).sup fun d => p ^ padicValNat p ((range d).prod fun i => r ^ d - r ^ i)

def factorCost (p q : ℕ) : ℕ :=
  q + max 1 (∏ r ∈ q.primeFactors, linearFactor p r (q.primeFactorsList.count r))

private theorem factorCost_eq {p : ℕ} (hp : p.Prime) (q : ℕ) : factorCost p q = transferFactor p q := by
  simp only [factorCost, transferFactor, linearFactor, sylowLinearBound, Nat.primeFactorsList_count_eq,
    Nat.factorization_def _ hp]

abbrev ExcludesNonabelianSimpleDivisors (q : ℕ) :=
  ¬ Even q ∨ ∀ d ∈ socleFactoredDivisors q,
    (d.primeFactors.card ≤ 2 ∨ (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, d ∣ a) ∨
      ∃ p ∈ d.primeFactors, failedSylowTest d p (d.primeFactorsList.count p)) ∨ d = 760 ∨ SeedFourteen.squareObstruction d

private theorem not_remaining_of_divisor_checks {q : ℕ} (h : ExcludesNonabelianSimpleDivisors q) : ¬ SeedFourteen.remainingNonsolvable q := by
  rcases h with h | h
  · exact fun hh => h hh.1
  · rintro ⟨_, hn⟩
    apply hn
    intro d hd
    rcases h d (socleFactoredDivisors_eq q ▸ hd) with h | h | h
    · exact Or.inl (impossibleProper_sound h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

def coveredChief (q b : ℕ) : Bool :=
  (certifiedChiefCaps.lookup q).any fun z => decide (b * z ≤ 2 ^ 138)

private theorem cost_le_of_coveredChief {q b : ℕ} (h : coveredChief q b = true) :
    b * solvableCost 15 q ≤ 2 ^ 138 := by
  unfold coveredChief at h
  cases he : certifiedChiefCaps.lookup q with
  | none => simp [he] at h
  | some z =>
    exact (Nat.mul_le_mul_left _ (solvableCost_le_of_lookup he)).trans (by simpa only [he, Option.any_some, decide_eq_true_eq] using h)

noncomputable def primeCheck (n p : ℕ) : Bool :=
  let q := n / p
  decide (p.Coprime q ∧
    (∀ d ∈ socleFactoredDivisors q, d ≡ 1 [MOD p] → d = 1 ∨ (p * (q / d)).Coprime (p - 1)) ∧
    ((q < 8192 ∧ factorCost p q * precedingCap q ≤ 2 ^ 138) ∨
      (ExcludesNonabelianSimpleDivisors q ∧ coveredChief q (factorCost p q) = true)))

private theorem primeCheck_sound {n p : ℕ} (hp : p ∈ n.primeFactors) (h : primeCheck n p = true) :
    HasAffordableTransfer 15 n (2 ^ 138) := by
  obtain ⟨hc, hd, hz⟩ := of_decide_eq_true h
  refine ⟨p, hp, hc, ?_, ?_⟩
  · simpa only [socleFactoredDivisors_eq] using hd
  rw [factorCost_eq (Nat.prime_of_mem_primeFactors hp)] at hz
  rcases hz with h | ⟨hs, ht⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨not_remaining_of_divisor_checks hs, cost_le_of_coveredChief ht⟩)

/-- A selected prime certifies a transfer row. A unit witness uses the structural tests on the order itself. -/
noncomputable def fifteenRowCheck (n p : ℕ) : Bool :=
  if n = 19683 then true else if n / p < p then largePrimeRowCheck n p
  else if p = 1 then decide (ExcludesNonabelianSimpleDivisors n ∧ coveredChief n 1 = true)
  else decide (p ∈ n.primeFactorsList) && primeCheck n p

theorem remainder_eq_zero_of_rowCheck {n p : ℕ} (hn : n < 32768) (h : fifteenRowCheck n p = true) :
    remainder 15 (2 ^ 138) n = 0 := by
  unfold fifteenRowCheck at h
  by_cases ht : n = 19683
  · subst n
    decide +kernel
  rw [ite_eq_right ht] at h
  have hz : ternaryBound n = none := by
    simp [ternaryBound, ht, show n ≠ 59049 by omega, show n ≠ 177147 by omega]
  unfold remainder
  rw [hz]
  split at h
  · exact ite_eq_left (affordable_of_largePrimeRowCheck h)
  split at h
  · obtain ⟨hs, hcost⟩ := of_decide_eq_true h
    have hc : solvableCost 15 n ≤ 2 ^ 138 := by simpa only [one_mul] using cost_le_of_coveredChief hcost
    rw [ite_eq_right (not_lt_of_ge hc), ite_eq_right (not_remaining_of_divisor_checks hs)]
    simp
  · obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp h
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr (Nat.mem_primeFactorsList'.mp (of_decide_eq_true hp))
    exact ite_eq_left (primeCheck_sound hmem hc)

/-- Each witness either marks a listed order or proves that the remainder vanishes. -/
noncomputable def supportBlockCheck (orders : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => (if p = 0 then orders.contains n else fifteenRowCheck n p) &&
      supportBlockCheck orders (n + 1) ps

theorem supportBlockCheck_sound {orders ps : List ℕ} {start n : ℕ}
    (hc : supportBlockCheck orders start ps = true) (hn : n < 32768)
    (hl : start ≤ n) (hu : n < start + ps.length) (hs : n ∉ orders.toFinset) :
    remainder 15 (2 ^ 138) n = 0 := by
  induction ps generalizing start with
  | nil => simp at hu; omega
  | cons p ps ih =>
    obtain ⟨h, ht⟩ := Bool.and_eq_true_iff.mp hc
    simp only [List.length_cons] at hu
    by_cases he : start = n
    · subst start
      by_cases hp : p = 0
      · simp [hp] at h
        exact (hs (List.mem_toFinset.mpr h)).elim
      · exact remainder_eq_zero_of_rowCheck hn (by simpa only [ite_eq_right hp] using h : fifteenRowCheck n p = true)
    · exact ih ht (by omega) (by omega)

end Erdos1160.FiniteRange
