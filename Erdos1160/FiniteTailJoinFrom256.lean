module

public import Erdos1160.FiniteTailJoinKnownFamilies
public import Erdos1160.LargeOddPartAfterPrimeSquares
public import Erdos1160.MixedOddThreeFixedSquareFrom256

/-!
# Using the quarter-bit table at the start of the effective tail
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem power_rate_at_56 : 64 * 16 * 56 < 2 ^ (56 - 1) := by decide

private theorem large_odd_part_budget_at_56 {m : ℕ} (hm : 256 ≤ m) :
    64 * 16 ≤ 2 ^ m :=
  (show 64 * 16 ≤ 2 ^ 10 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-- At one exponent from 256, the table-assisted effective power bound
supplies the comparison once the large odd-part allowance is available. -/
theorem cumulative_at_of_powerUpperBound_56_and_large_odd_part {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hlarge : 4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrate (k : ℕ) (hk : 56 ≤ k + 1) : 8 * 16 * (k + 1) < 2 ^ k := by
    have h := dyadic_power_rate_mono (by decide : 1 ≤ 56) hk power_rate_at_56
    rw [Nat.add_sub_cancel] at h
    exact (Nat.mul_le_mul_right _ (by decide : 8 * 16 ≤ 64 * 16)).trans_lt h
  have hdyadic := (Nat.mul_le_mul_left 8 (sum_oddPart_one_le g m)).trans_lt
    (eight_mul_sum_powers_lt hpower hrate (by omega) (by omega : 56 ≤ m))
  have hthree := oddPartThreeBound_from_256_of_powerUpperBound hpower m hm
  have hsmall := smallPrimeOddPartBound_of_powerUpperBound hpower m
    ((show smallPrimeTailCutoff 56 16 ≤ 256 by decide).trans hm)
  have hsolvable := solvableNineFifteenBound_of_powerUpperBound hpower m
    ((show solvableNineFifteenKernelWeightCutoff 56 16 25 ≤ 256 by decide).trans hm)
  have hnonsolvable := nonsolvableNineFifteenBound_of_powerUpperBound hpower m (by omega)
  have hsum := sum_oddPart_ne_one_le m
  have hsplit : ∑ n ∈ Ico 1 (2 ^ m), g n = ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  omega

/-- At one exponent from 256, the table-assisted effective power bound and
the narrowed large odd-part remainder give the strict comparison. -/
theorem cumulative_at_of_powerUpperBound_56_and_narrowed_large_odd_part {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hlarge : NarrowedLargeOddPartRemainderAt m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  cumulative_at_of_powerUpperBound_56_and_large_odd_part hpower hm
    (large_odd_part_bound_at_of_narrowed_remainder hpower hm (by omega)
      (large_odd_part_budget_at_56 hm) hlarge)

/-- From exponent 256, the pointwise square remainder suffices for the
strict comparison with the table-assisted power bound. -/
theorem cumulative_at_of_powerUpperBound_56_and_prime_square_remainder {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hlarge : PrimeSquareLargeOddPartRemainderAt m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  cumulative_at_of_powerUpperBound_56_and_large_odd_part hpower hm
    (large_odd_part_bound_at_of_prime_square_remainder_from_256 hpower hm (by omega)
      (large_odd_part_budget_at_56 hm) hlarge)

private theorem cumulative_before_256_of_uncovered_residuals {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenUncoveredBefore 256) :
    FiniteCumulative 256 := by
  have hrate : 64 * C * max 49 257 < 2 ^ (max 49 257 - 1) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)).trans_lt
      (dyadic_power_rate_mono (m := 257) (by decide : 1 ≤ 56) (by decide) power_rate_at_56)
  exact finiteCumulative_before_of_truncated_power_table (by decide) hearly hpower hrate hU hpowers hodd
    (finiteMixedEvenResidualBoundBefore_of_uncovered hU hpower hC hmixed)

private theorem finiteCumulative_331_of_uncovered_residuals_and_tail_from_256 {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenUncoveredBefore 256)
    (htail : PowerUpperBound 56 16 → ∀ m, 256 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m)) :
    FiniteCumulative 331 := by
  have hpower' := powerUpperBound_56_16_of_truncated_table hU hpower hC
  intro m hm11 hm331
  by_cases hm : m < 256
  · exact cumulative_before_256_of_uncovered_residuals hearly hpower hC hU hpowers hodd hmixed m hm11 hm
  · exact htail hpower' m (by omega) hm331

/-- The finite comparison uses the uncovered mixed-even count before 256
and the narrowed large odd-part count at each subsequent finite exponent. -/
theorem finiteCumulative_331_of_uncovered_residuals_from_256 {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenUncoveredBefore 256)
    (hlarge : ∀ m, 256 ≤ m → m < 331 → NarrowedLargeOddPartRemainderAt m) :
    FiniteCumulative 331 :=
  finiteCumulative_331_of_uncovered_residuals_and_tail_from_256 hearly hpower hC hU hpowers hodd hmixed
    (fun hpower' m hm hm331 =>
      cumulative_at_of_powerUpperBound_56_and_narrowed_large_odd_part hpower' hm (hlarge m hm hm331))

/-- The solvable prime-square count is available throughout the finite
interval from exponent 256 through 330. -/
theorem finiteCumulative_331_of_prime_square_remainder_from_256 {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenUncoveredBefore 256)
    (hlarge : ∀ m, 256 ≤ m → m < 331 → PrimeSquareLargeOddPartRemainderAt m) :
    FiniteCumulative 331 :=
  finiteCumulative_331_of_uncovered_residuals_and_tail_from_256 hearly hpower hC hU hpowers hodd hmixed
    (fun hpower' m hm hm331 =>
      cumulative_at_of_powerUpperBound_56_and_prime_square_remainder hpower' hm (hlarge m hm hm331))

private theorem erdos_1160_sum_from_seven_of_uncovered_residuals_and_tail_from_256
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenUncoveredBefore 256) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (htail : PowerUpperBound 56 16 → ∀ m, 256 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m)) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hpower' := powerUpperBound_56_16_of_truncated_table hU hpower le_rfl
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  have hearly := finiteCumulative_49_of_count_budgets hhorn hpowers hodd hmid
  intro m hm7
  by_cases hm : 256 ≤ m
  · exact htail hpower' m hm
  · by_cases hm10 : m ≤ 10
    · exact cumulative_of_horn hhorn hm7 hm10
    · exact cumulative_before_256_of_uncovered_residuals hearly hpower le_rfl hU hpowers hodd hmixed m
        (by omega) (by omega)

/-- With the existing quarter-bit table input, the comparison from
exponent seven needs the uncovered mixed-even count only through 255. -/
theorem erdos_1160_sum_from_seven_of_uncovered_residuals_from_256 (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenUncoveredBefore 256) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : NarrowedLargeOddPartRemainderBound 256) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_uncovered_residuals_and_tail_from_256 hhorn hternary hodd hmid hU hmixed hrank
    (fun hpower m hm => cumulative_at_of_powerUpperBound_56_and_narrowed_large_odd_part hpower hm (hlarge m hm))

/-- The strict cumulative comparison with the solvable prime-square groups
already counted from exponent 256. -/
theorem erdos_1160_sum_from_seven_of_prime_square_remainder_from_256 (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenUncoveredBefore 256) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : PrimeSquareLargeOddPartRemainderBound 256) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_uncovered_residuals_and_tail_from_256 hhorn hternary hodd hmid hU hmixed hrank
    (fun hpower m hm => cumulative_at_of_powerUpperBound_56_and_prime_square_remainder hpower hm (hlarge m hm))

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_uncovered_residuals_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_uncovered_residuals_from_256

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_prime_square_remainder_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_prime_square_remainder_from_256
