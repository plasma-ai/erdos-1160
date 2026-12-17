module

public import Erdos1160.LargeOddPartAfterPrimeCubes
public import Erdos1160.OddPartTwentySevenResidualCount

import all Erdos1160.CumulativeFiniteResidualCounts

/-!
# The large odd-part remainder after counting all prime-cube odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The large odd-part remainder after removing the remaining cube 27. -/
abbrev LargeOddPartRemainderAfterTwentySevenAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesAndAt (fun n => oddPart n = 27) m

/-- The remainder after counting all prime-cube odd parts. -/
def LargeOddPartRemainderAfterTwentySevenBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterTwentySevenAt m

/-- Odd part 27 consumes the same per-order allowance as the other
closed families. -/
theorem large_odd_part_bound_at_of_remainder_after_twenty_seven {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) (hother : LargeOddPartRemainderAfterTwentySevenAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_and
    (fun n => oddPart n = 27) hpower hm hM hbudget ?_ hother
  intro n _ hn h27
  have heq : 2 ^ n.factorization 2 * 27 = n := h27 ▸ two_pow_mul_oddPart n
  simp only [h27]
  rw [← heq]
  exact mul_odd_part_twenty_seven_order_le hpower hm hM hbudget (heq.symm ▸ hn)
    (gWith_odd_part_twenty_seven_residual_le _)

/-- The large odd-part comparison follows from the count after all
prime-cube odd parts at every exponent above the cutoff. -/
theorem largeOddPartBound_of_remainder_after_twenty_seven {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 10 * M ≤ 7 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : LargeOddPartRemainderAfterTwentySevenBound T) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_remainder_after_twenty_seven hpower
    (hT.trans hm) (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

/-- The strict cumulative comparison with all prime-cube odd parts counted
above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_first_three_and_remainder_after_twenty_seven {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterTwentySevenBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts_and_tail hT hT' ?_
    hodd hmid hU hmixed hrank ?_
  · intro m hm7 hm10
    by_cases hm9 : m ≤ 9
    · exact hsmall m hm7 hm9
    obtain rfl : m = 10 := by omega
    exact cumulative_ten_of_next_upper_subtotal (hmid.hornUpperSubtotal.trans (by decide))
  · intro hpower hbudget
    exact largeOddPartBound_of_remainder_after_twenty_seven hpower hT (by omega) hbudget hlarge

/-- Strict comparisons through exponent 48 and the residual counts give
the cumulative comparison with all prime cubes counted above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_twenty_seven {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterTwentySevenBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank (fun hpower hbudget =>
      largeOddPartBound_of_remainder_after_twenty_seven hpower hT (by omega) hbudget hlarge)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_twenty_seven

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_twenty_seven
