module

public import Erdos1160.LargeAbelianOddKernelTail
public import Erdos1160.LargeOddPartRemainder
public import Erdos1160.LargeSolvablePrimeTail
public import Erdos1160.PrimeOddPartAffine

@[expose] public section

open Finset

namespace Erdos1160

/-- An even order with prime odd part. -/
def EvenPrimeOddPartOrder (n : ℕ) : Prop := (oddPart n).Prime ∧ 2 ∣ n

open Classical in
/-- The large odd-part estimate after removing all even orders with prime odd part. -/
def EvenPrimeOddPartRemainderBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m →
    8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
      ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n,
      gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
        ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤ g (2 ^ m)

open Classical in
/-- All even orders with prime odd part fit the large odd-part comparison
budget at the existing cutoff. -/
theorem largeOddPartBound_of_remainder_after_even_primes {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 56 * M ≤ 55 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : EvenPrimeOddPartRemainderBound T) :
    LargeOddPartBound T := by
  apply largeOddPartBound_of_prime_cofactor_remainder_budget hpower hT hM (by omega)
  intro m hm
  let orders := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let remaining (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let abelianKernel (n : ℕ) := HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n)
  let withoutNormalTwo (n : ℕ) := fun G =>
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let pending (n : ℕ) := fun G => remaining n G ∧ ¬ abelianKernel n G
  let primeOrders := orders.filter EvenPrimeOddPartOrder
  let otherOrders := orders.filter (fun n => ¬ EvenPrimeOddPartOrder n)
  let primeCount := ∑ n ∈ primeOrders, gWith (remaining n) n
  let kernelCount := ∑ n ∈ otherOrders, gWith (abelianKernel n) n
  let pendingCount := ∑ n ∈ otherOrders, gWith (pending n) n
  have hbudget' := hbudget.trans (Nat.pow_le_pow_right (by decide) hm)
  have hprime : 64 * primeCount ≤ g (2 ^ m) := by
    let f (n : ℕ) := if oddPart n % 4 = 3 then gWith (withoutNormalTwo n) n
      else gWith (SolvablePrimeResidual (oddPart n)) n
    have hmono (n : ℕ) (hprime : EvenPrimeOddPartOrder n) : gWith (remaining n) n ≤ f n := by
      by_cases h4 : oddPart n % 4 = 3
      · simp only [f, ite_eq_left h4]
        apply Set.ncard_le_ncard _ (classesWith_finite _ _)
        apply Set.image_mono
        rintro G ⟨hG, _, hTwo⟩
        exact ⟨hG, hTwo⟩
      · simp only [f, ite_eq_right h4]
        apply Set.ncard_le_ncard _ (classesWith_finite _ _)
        apply Set.image_mono
        rintro G ⟨hG, hrem⟩
        have hn : n ≠ 0 := hG ▸ Nat.card_pos.ne'
        have hp2 : oddPart n ≠ 2 := by
          have ho := odd_oddPart hn
          intro he
          rw [he] at ho
          exact (by decide : ¬ Odd 2) ho
        have hsolv := isSolvable_of_card_two_pow_mul_prime hprime.1 hp2
          (hG.trans (two_pow_mul_oddPart n).symm)
        exact ⟨hG, hsolv, hrem⟩
    have hsub : primeOrders ⊆
        (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n) := by
      intro n hn
      obtain ⟨hord, hprime⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge, hprime⟩
    have hcount := sum_le_sum (s := primeOrders) (fun n hn => hmono n (mem_filter.mp hn).2)
    exact (Nat.mul_le_mul_left _ (hcount.trans (sum_le_sum_of_subset hsub))).trans
      (mul_sum_large_prime_mixed_classes_le hpower (hT.trans hm) (by omega) hbudget')
  have hkernel : 64 * kernelCount ≤ g (2 ^ m) := by
    have hsub : otherOrders ⊆ (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n) := by
      intro n hn
      obtain ⟨hord, _⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge⟩
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le hpower
        (hT.trans hm) (by omega) hbudget')
  have hpending : 8 * pendingCount ≤ g (2 ^ m) := by
    simpa only [pendingCount, otherOrders, orders, pending, remaining, abelianKernel,
      filter_filter, and_assoc] using hother m hm
  have hsplit (n : ℕ) : gWith (remaining n) n ≤ gWith (abelianKernel n) n + gWith (pending n) n := by
    have hcover : classesWith (remaining n) n ⊆
        classesWith (abelianKernel n) n ∪ classesWith (pending n) n := by
      rintro _ ⟨G, ⟨hG, hrem⟩, rfl⟩
      by_cases hk : abelianKernel n G
      · exact Or.inl ⟨G, ⟨hG, hk⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, hrem, hk⟩, rfl⟩
    exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have hsum : (∑ n ∈ orders, gWith (remaining n) n) ≤ primeCount + (kernelCount + pendingCount) := by
    rw [← sum_filter_add_sum_filter_not orders EvenPrimeOddPartOrder (fun n => gWith (remaining n) n)]
    apply Nat.add_le_add_left
    rw [← sum_add_distrib]
    exact sum_le_sum (fun n _ => hsplit n)
  change 32 * (∑ n ∈ orders, gWith (remaining n) n) ≤ 5 * g (2 ^ m)
  omega

end Erdos1160

/-- info: 'Erdos1160.largeOddPartBound_of_remainder_after_even_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.largeOddPartBound_of_remainder_after_even_primes
