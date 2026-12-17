module

public import Erdos1160.LargeAbelianOddKernelTail
public import Erdos1160.LargeOddPartRemainder
public import Erdos1160.LargePrimeThreeModFourTail

@[expose] public section

open Finset

namespace Erdos1160

/-- An even order with prime odd part congruent to three modulo four. -/
def PrimeThreeModFourEvenOrder (n : ℕ) : Prop :=
  (oddPart n).Prime ∧ 2 ∣ n ∧ oddPart n % 4 = 3

open Classical in
/-- The large odd-part remainder at one exponent after counting the
abelian odd-kernel family and the specified even orders of prime odd part. -/
def NarrowedLargeOddPartRemainderAt (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ PrimeThreeModFourEvenOrder n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤
    g (2 ^ m)

/-- The narrowed remainder budget at every exponent above the cutoff. -/
def NarrowedLargeOddPartRemainderBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → NarrowedLargeOddPartRemainderAt m

open Classical in
/-- The two additional families use one sixty-fourth of the dyadic count
each and together fit the allowance left by the first three families. -/
theorem large_odd_part_bound_at_of_narrowed_remainder {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm256 : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : 64 * C ≤ 2 ^ m) (hother : NarrowedLargeOddPartRemainderAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_prime_cofactor_remainder_budget hpower hm256 hM (by omega)
  let orders := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let remaining (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let abelianKernel (n : ℕ) := HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n)
  let withoutNormalTwo (n : ℕ) := fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let pending (n : ℕ) := fun G => remaining n G ∧ ¬ abelianKernel n G
  let primeOrders := orders.filter PrimeThreeModFourEvenOrder
  let otherOrders := orders.filter (fun n => ¬ PrimeThreeModFourEvenOrder n)
  let primeCount := ∑ n ∈ primeOrders, gWith (remaining n) n
  let kernelCount := ∑ n ∈ otherOrders, gWith (abelianKernel n) n
  let pendingCount := ∑ n ∈ otherOrders, gWith (pending n) n
  have hprime : 64 * primeCount ≤ g (2 ^ m) := by
    have hmono (n : ℕ) : gWith (remaining n) n ≤ gWith (withoutNormalTwo n) n := by
      apply Set.ncard_le_ncard _ (classesWith_finite _ _)
      apply Set.image_mono
      rintro G ⟨hG, _, hTwo⟩
      exact ⟨hG, hTwo⟩
    have hsub : primeOrders ⊆
        (Ico 1 (2 ^ m)).filter (fun n =>
          17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n ∧ oddPart n % 4 = 3) := by
      intro n hn
      obtain ⟨hord, hprime⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge, hprime⟩
    have hcount := sum_le_sum (s := primeOrders) (fun n _ => hmono n)
    exact (Nat.mul_le_mul_left _ (hcount.trans (sum_le_sum_of_subset hsub))).trans
      (mul_sum_large_prime_three_mod_four_classes_le hpower hm256 (by omega) hbudget)
  have hkernel : 64 * kernelCount ≤ g (2 ^ m) := by
    have hsub : otherOrders ⊆ (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n) := by
      intro n hn
      obtain ⟨hord, _⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge⟩
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le hpower
        hm256 (by omega) hbudget)
  have hpending : 8 * pendingCount ≤ g (2 ^ m) := by
    simpa only [pendingCount, otherOrders, orders, pending, remaining, abelianKernel,
      NarrowedLargeOddPartRemainderAt, filter_filter, and_assoc] using hother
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
    rw [← sum_filter_add_sum_filter_not orders PrimeThreeModFourEvenOrder (fun n => gWith (remaining n) n)]
    apply Nat.add_le_add_left
    rw [← sum_add_distrib]
    exact sum_le_sum (fun n _ => hsplit n)
  change 32 * (∑ n ∈ orders, gWith (remaining n) n) ≤ 5 * g (2 ^ m)
  omega

/-- A uniform narrowed remainder budget gives the large odd-part bound
at every exponent above the cutoff. -/
theorem largeOddPartBound_of_narrowed_remainder {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 56 * M ≤ 55 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : NarrowedLargeOddPartRemainderBound T) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_narrowed_remainder hpower (hT.trans hm)
    (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

end Erdos1160

/-- info: 'Erdos1160.largeOddPartBound_of_narrowed_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.largeOddPartBound_of_narrowed_remainder
