module

public import Erdos1160.CumulativeTenFromNextSubtotal
public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.FiniteTailJoinFrom256
public import Erdos1160.LargeOddPartAfterEvenPrimes
public import Erdos1160.TernaryRankPresentationCount

/-!
# The cumulative comparison from finite and large-order count remainders
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem erdos_1160_sum_from_seven_of_finite_residual_counts_and_tail {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hprefix : ∀ m, 7 ≤ m → m < 49 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1))
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenResidualBoundBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (htail : PowerUpperBound 56 16 → 64 * 16 ≤ 2 ^ T → LargeOddPartBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hpower' := powerUpperBound_56_16_of_truncated_table hU hpower le_rfl
  have hpowers : OddPrimePowerHigmanBound :=
    oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved
  have hodd' := mixedOddOrderCountBoundBelow_of_nonsolvable_counts hodd
  have hearly : FiniteCumulative 49 := fun m hm11 hm49 => hprefix m (by omega) hm49
  have hfinite := finiteCumulative_before_of_truncated_power_table_and_finite_odd_envelope
    hT' hearly hpower (by decide +kernel) hU hpowers hodd' hmixed
  have hbudget : 64 * 16 ≤ 2 ^ T :=
    (show 64 * 16 ≤ 2 ^ 10 by decide).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hlarge' := htail hpower' hbudget
  intro m hm7
  by_cases hm : T ≤ m
  · exact cumulative_at_of_powerUpperBound_56_and_large_odd_part hpower' (hT.trans hm) (hlarge' m hm)
  · by_cases hm49 : m < 49
    · exact hprefix m hm7 hm49
    · exact hfinite m (by omega) (by omega)

/-- Join the finite comparison to the effective tail at any exponent from
256 through 331. The nonsolvable odd-order count ends at the last finite
exponent, and the large odd-part count excludes all even prime odd parts. -/
theorem erdos_1160_sum_from_seven_of_finite_residual_counts {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hprefix : ∀ m, 7 ≤ m → m < 49 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1))
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenResidualBoundBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : EvenPrimeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_residual_counts_and_tail hT hT' hprefix hodd hU hmixed hrank
    (fun hpower hbudget =>
      largeOddPartBound_of_remainder_after_even_primes hpower hT (by omega) hbudget hlarge)

/-- The verified small odd-part budgets discharge their shares of the
finite mixed-even allowance. -/
theorem erdos_1160_sum_from_seven_of_uncovered_finite_residual_counts {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331) (hhorn : HornCounts)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : EvenPrimeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hpowers : OddPrimePowerHigmanBound :=
    oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved
  have hodd' := mixedOddOrderCountBoundBelow_of_nonsolvable_counts hodd
  have hearly := finiteCumulative_49_of_finite_odd_envelope (by omega : 48 ≤ T - 1)
    hhorn hpowers hodd' hmid
  refine erdos_1160_sum_from_seven_of_finite_residual_counts hT hT' ?_ hodd hU
    (finiteMixedEvenResidualBoundBefore_of_uncovered hU hpower le_rfl hmixed) hrank hlarge
  intro m hm7 hm49
  by_cases hm10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm7 hm10
  · exact hearly m (by omega) hm49

private theorem erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (htail : PowerUpperBound 56 16 → 64 * 16 ≤ 2 ^ T → LargeOddPartBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  refine erdos_1160_sum_from_seven_of_finite_residual_counts_and_tail hT hT' ?_ hodd hU
    (finiteMixedEvenResidualBoundBefore_of_uncovered hU hpower le_rfl hmixed) hrank htail
  intro m hm7 hm49
  by_cases hm10 : m ≤ 10
  · exact hsmall m hm7 hm10
  · exact hearly m (by omega) hm49

private theorem erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts_and_tail {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (htail : PowerUpperBound 56 16 → 64 * 16 ≤ 2 ^ T → LargeOddPartBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hpowers : OddPrimePowerHigmanBound :=
    oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved
  have hodd' := mixedOddOrderCountBoundBelow_of_nonsolvable_counts hodd
  have hearly := finiteCumulative_49_of_finite_odd_envelope_and_seed (by omega : 48 ≤ T - 1)
    (middle_cumulative_seed_of_count_bounds hmid) hpowers hodd' hmid
  exact erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank htail

/-- The early comparisons and the remaining group counts give the strict
cumulative comparison from exponent seven. -/
theorem erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : EvenPrimeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts_and_tail hT hT' hsmall
    hodd hmid hU hmixed hrank
    (fun hpower hbudget =>
      largeOddPartBound_of_remainder_after_even_primes hpower hT (by omega) hbudget hlarge)

/-- The exponent-eleven subtotal supplies the exponent-ten comparison. -/
theorem erdos_1160_sum_from_seven_of_first_three_and_uncovered_finite_residual_counts {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : EvenPrimeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts hT hT' ?_
    hodd hmid hU hmixed hrank hlarge
  intro m hm7 hm10
  by_cases hm9 : m ≤ 9
  · exact hsmall m hm7 hm9
  obtain rfl : m = 10 := by omega
  exact cumulative_ten_of_next_upper_subtotal (hmid.hornUpperSubtotal.trans (by decide))

/-- The first three comparisons and the residual counts give the strict
cumulative comparison, with solvable prime-square odd parts counted from
any cutoff between 256 and 331. -/
theorem erdos_1160_sum_from_seven_of_first_three_and_prime_square_remainder {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : PrimeSquareLargeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts_and_tail hT hT' ?_
    hodd hmid hU hmixed hrank ?_
  · intro m hm7 hm10
    by_cases hm9 : m ≤ 9
    · exact hsmall m hm7 hm9
    obtain rfl : m = 10 := by omega
    exact cumulative_ten_of_next_upper_subtotal (hmid.hornUpperSubtotal.trans (by decide))
  · intro hpower hbudget
    exact largeOddPartBound_of_prime_square_remainder_from_256 hpower hT (by omega) hbudget hlarge

/-- Strict comparisons through exponent 48 and the remaining counts give
the cumulative comparison with solvable prime-square odd parts counted. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_prime_square_remainder {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : PrimeSquareLargeOddPartRemainderBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank (fun hpower hbudget =>
      largeOddPartBound_of_prime_square_remainder_from_256 hpower hT (by omega) hbudget hlarge)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_uncovered_finite_residual_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_uncovered_finite_residual_counts

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_prime_square_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_prime_square_remainder

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_prime_square_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_prime_square_remainder
