module

public import Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenSupportCertificate
import all Erdos1160.SeedThirteenPrimeSocleDivisors

/-! # Evaluate divisor tests using the two divisors of each prime factor -/

@[expose] public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.FiniteRange

open scoped Pointwise in
noncomputable def smallDivisors (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅ else (n.primeFactorsList.map fun p => ({1, p} : Finset ℕ)).prod

private theorem smallDivisors_eq (n : ℕ) : smallDivisors n = socleFactoredDivisors n := by
  have he := List.map_congr_left (l := n.primeFactorsList) (f := Nat.divisors)
    (g := fun p => ({1, p} : Finset ℕ)) (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).divisors)
  simp only [smallDivisors, socleFactoredDivisors, he]

abbrev smallSylowTest (m p v : ℕ) :=
  ∀ r ∈ smallDivisors (m / p ^ v), ¬ (1 < r ∧ r ≡ 1 [MOD p] ∧
    (32 < r ∨ m ∣ r.factorial) ∧ (v = 1 → ¬ (m / r).Coprime (p - 1) ∧
      (r = p + 1 → m / r ∣ p * (p - 1))))

abbrev smallSquareTest (m : ℕ) :=
  ∃ p ∈ m.primeFactors, m.primeFactorsList.count p = 2 ∧
    ∀ d ∈ smallDivisors (m / p ^ 2), 1 < d → d ≡ 1 [MOD p] →
      (m / p ^ 2 / d).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))

private theorem smallSquareTest_iff (m : ℕ) : smallSquareTest m ↔ SeedFourteen.squareObstruction m := by
  simp only [smallSquareTest, SeedFourteen.squareObstruction, Nat.primeFactorsList_count_eq,
    smallDivisors_eq, socleFactoredDivisors_eq]

abbrev smallSimpleTest (q : ℕ) :=
  ¬ Even q ∨ ∀ d ∈ smallDivisors q,
    (d.primeFactors.card ≤ 2 ∨ (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, d ∣ a) ∨
      ∃ p ∈ d.primeFactors, smallSylowTest d p (d.primeFactorsList.count p)) ∨
      d = 760 ∨ smallSquareTest d

private theorem smallSimpleTest_iff (q : ℕ) : smallSimpleTest q ↔ ExcludesNonabelianSimpleDivisors q := by
  simp only [smallSimpleTest, smallSylowTest, ExcludesNonabelianSimpleDivisors, failedSylowTest, smallDivisors_eq, smallSquareTest_iff]

noncomputable def smallPrimeCheck (n p : ℕ) : Bool :=
  let q := n / p
  decide (p.Coprime q ∧
    (∀ d ∈ smallDivisors q, d ≡ 1 [MOD p] → d = 1 ∨ (p * (q / d)).Coprime (p - 1)) ∧
    ((q < 8192 ∧ factorCost p q * precedingCap q ≤ 2 ^ 138) ∨
      (smallSimpleTest q ∧ coveredChief q (factorCost p q) = true)))

private theorem smallPrimeCheck_eq (n p : ℕ) : smallPrimeCheck n p = primeCheck n p := by
  apply Bool.eq_iff_iff.mpr
  simp only [smallPrimeCheck, primeCheck, decide_eq_true_eq, smallDivisors_eq, smallSimpleTest_iff]

noncomputable def smallRowCheck (n p : ℕ) : Bool :=
  if n = 19683 then true else if n / p < p then largePrimeRowCheck n p
  else if p = 1 then decide (smallSimpleTest n ∧ coveredChief n 1 = true)
  else decide (p ∈ n.primeFactorsList) && smallPrimeCheck n p

private theorem smallRowCheck_eq (n p : ℕ) : smallRowCheck n p = fifteenRowCheck n p := by
  by_cases ht : n = 19683
  · simp only [smallRowCheck, fifteenRowCheck, ite_eq_left ht]
  by_cases hs : n / p < p
  · simp only [smallRowCheck, fifteenRowCheck, ite_eq_right ht, ite_eq_left hs]
  by_cases hp : p = 1
  · apply Bool.eq_iff_iff.mpr
    simp only [smallRowCheck, fifteenRowCheck, ite_eq_right ht, ite_eq_right hs, ite_eq_left hp, decide_eq_true_eq, smallSimpleTest_iff]
  · simp only [smallRowCheck, fifteenRowCheck, ite_eq_right ht, ite_eq_right hs, ite_eq_right hp, smallPrimeCheck_eq]

noncomputable def smallSupportBlockCheck (orders : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => (if p = 0 then orders.contains n else smallRowCheck n p) &&
      smallSupportBlockCheck orders (n + 1) ps

theorem smallSupportBlockCheck_eq (orders : List ℕ) (n : ℕ) (ps : List ℕ) :
    smallSupportBlockCheck orders n ps = supportBlockCheck orders n ps := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => simp only [smallSupportBlockCheck, supportBlockCheck, smallRowCheck_eq, ih]

end Erdos1160.FiniteRange
