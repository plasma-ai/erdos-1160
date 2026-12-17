module

public import Erdos1160.LargeOddPartAfterTwentySeven
public import Erdos1160.PrimeFourthResidualCount

import all Erdos1160.CumulativeFiniteResidualCounts

/-!
# The large odd-part remainder after counting prime fourth powers
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The odd part is the fourth power of a prime at least five. -/
def PrimeFourthOddPartOrder (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ 5 ≤ p ∧ oddPart n = p ^ 4

/-- The large odd-part remainder after counting every prime cube and
the fourth powers of primes at least five. -/
abbrev LargeOddPartRemainderAfterPrimeFourthsAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesAndAt
    (fun n => oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The large odd-part remainder at every exponent above the cutoff. -/
def LargeOddPartRemainderAfterPrimeFourthsBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterPrimeFourthsAt m

/-- The fourth-power orders and odd part 27 use the established
per-order allowance for the counted families. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_fourths {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) (hother : LargeOddPartRemainderAfterPrimeFourthsAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_and
    (fun n => oddPart n = 27 ∨ PrimeFourthOddPartOrder n) hpower hm hM hbudget ?_ hother
  intro n _ hn hs
  rcases hs with h27 | ⟨p, hp, hp5, hodd⟩
  · have heq : 2 ^ n.factorization 2 * 27 = n := h27 ▸ two_pow_mul_oddPart n
    simp only [h27]
    rw [← heq]
    exact mul_odd_part_twenty_seven_order_le hpower hm hM hbudget (heq.symm ▸ hn)
      (gWith_odd_part_twenty_seven_residual_le _)
  · have heq : 2 ^ n.factorization 2 * p ^ 4 = n := hodd ▸ two_pow_mul_oddPart n
    simp only [hodd]
    rw [← heq]
    exact mul_prime_fourth_residual_order_count_le hpower hm hM hbudget hp hp5 (heq.symm ▸ hn)

/-- The large odd-part comparison from any cutoff at least 256. -/
theorem largeOddPartBound_of_remainder_after_prime_fourths {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 10 * M ≤ 7 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : LargeOddPartRemainderAfterPrimeFourthsBound T) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_remainder_after_prime_fourths hpower
    (hT.trans hm) (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

/-- Strict comparisons through exponent 48 and the residual counts give
the cumulative comparison with prime fourth powers counted above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_fourths {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterPrimeFourthsBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank (fun hpower hbudget =>
      largeOddPartBound_of_remainder_after_prime_fourths hpower hT (by omega) hbudget hlarge)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_fourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_fourths
