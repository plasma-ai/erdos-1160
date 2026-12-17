module

public import Erdos1160.BoundedOddPrimeTimesPrimePower
public import Erdos1160.EventualSolvableLargeOddPartRemainder
public import Erdos1160.OddThirtyThreeWeightedTail
public import Erdos1160.RelativeBoundedOddTail

import all Erdos1160.EventualOddTwentyOneRemainder
import all Erdos1160.LargeOddPartAfterPrimeCubes

/-!
# Removing bounded odd parts from the eventual large odd-part remainder
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The odd part lies in the bounded range and has few distinct prime factors
relative to its binary logarithm. -/
abbrev BoundedOddPartWithFewPrimes (Q n : ℕ) : Prop :=
  oddPart n ≤ Q ∧ 5 ≤ (oddPart n).log2 ∧
    9 * (oddPart n).primeFactors.card < 2 * (oddPart n).log2

open Classical in
noncomputable def eventualRemainderAfterSolvableOrders (m : ℕ) : Finset ℕ :=
  (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧
    ¬ PrimeSquareOddPartOrder n ∧ ¬ PrimeCubeOddPartOrder n ∧
    ¬ (oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n ∨ RelativeSmallOddPartOrder n)

def eventualRemainderAfterSolvableClasses (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoComplementOrSolvable (oddPart n) G ∧
    ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G

open Classical in
/-- The remaining orders retain seven parts in sixty-four of the dyadic
count after the bounded odd-part contribution. -/
def LargeOddPartRemainderAfterBoundedOddAt (Q m : ℕ) : Prop :=
  64 * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => ¬ BoundedOddPartWithFewPrimes Q n),
    gWith (eventualRemainderAfterSolvableClasses n) n) ≤ 7 * g (2 ^ m)

open Classical in
/-- The remaining orders retain seven parts in sixty-four of the dyadic
count after the bounded odd parts and odd part thirty-three are counted. -/
def LargeOddPartRemainderAfterBoundedOddAndThirtyThreeAt (Q m : ℕ) : Prop :=
  64 * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter
    (fun n => ¬ (BoundedOddPartWithFewPrimes Q n ∨ oddPart n = 33)),
    gWith (eventualRemainderAfterSolvableClasses n) n) ≤ 7 * g (2 ^ m)

open Classical in
/-- The remaining orders retain seven parts in sixty-four after counting
the bounded families. The prime-times-prime-power range includes thirty-three. -/
def LargeOddPartRemainderAfterBoundedOddAndPrimeTimesPrimePowerAt (Q m : ℕ) : Prop :=
  64 * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter
    (fun n => ¬ (BoundedOddPartWithFewPrimes Q n ∨ BoundedOddPartPrimeTimesPrimePower (max Q 33) n)),
    gWith (eventualRemainderAfterSolvableClasses n) n) ≤ 7 * g (2 ^ m)

open Classical in
private theorem largeOddPartRemainderAfterSolvableAt_of_counted_orders {m : ℕ} (P : ℕ → Prop)
    (hcounted : 64 * (∑ n ∈ Ico 1 (2 ^ m) with P n, g n) ≤ g (2 ^ m))
    (hother : 64 * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => ¬ P n),
      gWith (eventualRemainderAfterSolvableClasses n) n) ≤ 7 * g (2 ^ m)) :
    LargeOddPartRemainderAfterSolvableAt m := by
  classical
  let s := eventualRemainderAfterSolvableOrders m
  let f (n : ℕ) := gWith (eventualRemainderAfterSolvableClasses n) n
  have hcover : s.filter P ⊆ (Ico 1 (2 ^ m)).filter P := by
    intro n hn
    obtain ⟨hns, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hns).1, hp⟩
  have hcount (n : ℕ) : f n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  have hnew : 64 * (∑ n ∈ s.filter P, f n) ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left _ ((sum_le_sum (fun n _ => hcount n)).trans
      (sum_le_sum_of_subset hcover))).trans hcounted
  change 64 * (∑ n ∈ s.filter (fun n => ¬ P n), f n) ≤ 7 * g (2 ^ m) at hother
  have hsplit : (∑ n ∈ s.filter P, f n) + (∑ n ∈ s.filter (fun n => ¬ P n), f n) = ∑ n ∈ s, f n :=
    sum_filter_add_sum_filter_not s P f
  have htotal : 8 * (∑ n ∈ s, f n) ≤ g (2 ^ m) := by
    rw [← hsplit]
    omega
  unfold LargeOddPartRemainderAfterSolvableAt
    LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt LargeOddPartRemainderAfterPrimeCubesWithAt
  calc
    _ = 8 * (∑ n ∈ s, f n) := by
      congr 1
      apply sum_congr
      · ext n
        simp only [s, eventualRemainderAfterSolvableOrders, mem_filter]
      · intro n _
        rfl
    _ ≤ _ := htotal

/-- The remaining rank and large odd-part estimates give the eventual
comparison after the bounded odd-part contribution. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd {Q : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterBoundedOddAt Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hbounded := eventually_mul_sum_relative_bounded_odd_parts_le hpower Q 64
  have hlarge : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterSolvableAt m := by
    filter_upwards [hbounded, hother] with m hb ho
    refine largeOddPartRemainderAfterSolvableAt_of_counted_orders (BoundedOddPartWithFewPrimes Q) ?_ ?_
    · convert hb using 2
      congr 1
      ext n
      simp only [BoundedOddPartWithFewPrimes, mem_filter]
    · unfold LargeOddPartRemainderAfterBoundedOddAt at ho
      convert ho using 2
      congr 1
      ext n
      simp only [mem_filter]
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlarge
  exact erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable hrank hT

/-- The two odd-part counts leave the same allowance for the remaining
large odd-part classes in the eventual comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_thirty_three {Q : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterBoundedOddAndThirtyThreeAt Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  classical
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hbounded := eventually_mul_sum_relative_bounded_odd_parts_le hpower Q 128
  have hthirtyThree := eventually_mul_sum_odd_thirty_three_le hpower 128
  have hlarge : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterSolvableAt m := by
    filter_upwards [hbounded, hthirtyThree, hother] with m hb h33 ho
    let P (n : ℕ) := BoundedOddPartWithFewPrimes Q n ∨ oddPart n = 33
    have hcover : (∑ n ∈ Ico 1 (2 ^ m) with P n, g n) ≤
        (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartWithFewPrimes Q n, g n) +
          (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 33, g n) := by
      simp only [P, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      by_cases hn : BoundedOddPartWithFewPrimes Q n <;>
        by_cases hn33 : oddPart n = 33 <;> simp [hn, hn33]
    have hbudget : 64 * (∑ n ∈ Ico 1 (2 ^ m) with P n, g n) ≤ g (2 ^ m) := by
      change 128 * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartWithFewPrimes Q n, g n) ≤
        g (2 ^ m) at hb
      omega
    refine largeOddPartRemainderAfterSolvableAt_of_counted_orders P ?_ ?_
    · convert hbudget using 2
      congr 1
      ext n
      simp only [mem_filter]
    · unfold LargeOddPartRemainderAfterBoundedOddAndThirtyThreeAt at ho
      convert ho using 2
      congr 1
      ext n
      simp only [P, mem_filter]
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlarge
  exact erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable hrank hT

/-- Counting the bounded prime-times-prime-power family preserves the
large odd-part allowance used by the eventual comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_prime_times_prime_power
    {Q : ℕ} (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterBoundedOddAndPrimeTimesPrimePowerAt Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  classical
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hbounded := eventually_mul_sum_relative_bounded_odd_parts_le hpower Q 128
  have hprimePower := eventually_mul_sum_bounded_odd_prime_times_prime_power_le hpower (max Q 33) 128
  have hlarge : ∀ᶠ m : ℕ in atTop, LargeOddPartRemainderAfterSolvableAt m := by
    filter_upwards [hbounded, hprimePower, hother] with m hb hp ho
    let P (n : ℕ) := BoundedOddPartWithFewPrimes Q n ∨ BoundedOddPartPrimeTimesPrimePower (max Q 33) n
    have hcover : (∑ n ∈ Ico 1 (2 ^ m) with P n, g n) ≤
        (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartWithFewPrimes Q n, g n) +
          (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartPrimeTimesPrimePower (max Q 33) n, g n) := by
      simp only [P, filter_or]
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
    have hbudget : 64 * (∑ n ∈ Ico 1 (2 ^ m) with P n, g n) ≤ g (2 ^ m) := by
      change 128 * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartWithFewPrimes Q n, g n) ≤
        g (2 ^ m) at hb
      omega
    refine largeOddPartRemainderAfterSolvableAt_of_counted_orders P ?_ ?_
    · convert hbudget using 2
      congr 1
      ext n
      simp only [mem_filter]
    · unfold LargeOddPartRemainderAfterBoundedOddAndPrimeTimesPrimePowerAt at ho
      convert ho using 2
      congr 1
      ext n
      simp only [P, mem_filter]
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlarge
  exact erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable hrank hT

end Erdos1160

/--
info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd

/--
info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_thirty_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_thirty_three

/--
info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_prime_times_prime_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_bounded_odd_and_prime_times_prime_power
