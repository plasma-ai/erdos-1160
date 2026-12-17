module

public import Erdos1160.FifteenEarlyTail
public import Erdos1160.MiddleRangeAssembly
public import Erdos1160.MixedOddThreeTotalBound
public import Erdos1160.NarrowedLargeOddPartRemainder
public import Erdos1160.PowerSplit
public import Erdos1160.Reduction
public import Erdos1160.RefinedBounds

/-!
# The finite comparison below the numerical tail
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem power_rate_at_257 (C : ℕ) (hC : C ≤ 16) : 64 * C * 257 < 2 ^ (257 - 1) := by
  calc
    _ ≤ 64 * 16 * 257 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
    _ < 2 ^ 19 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 19 ≤ 257 - 1)

/-- At a single exponent, the effective power bound and the five
odd-part budgets give the strict cumulative comparison. -/
theorem cumulative_at_of_powerUpperBound_257_and_odd_budgets {C m : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) (hm : 257 ≤ m)
    (hodd : 8 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) ≤ 7 * g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrate (k : ℕ) (hk : 257 ≤ k + 1) : 8 * C * (k + 1) < 2 ^ k := by
    have h := dyadic_power_rate_mono (by decide : 1 ≤ 257) hk (power_rate_at_257 C hC)
    rw [Nat.add_sub_cancel] at h
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by decide : 8 ≤ 64))).trans_lt h
  have hdyadic := (Nat.mul_le_mul_left 8 (sum_oddPart_one_le g m)).trans_lt
    (eight_mul_sum_powers_lt hpower hrate (by omega) hm)
  have hsplit : ∑ n ∈ Ico 1 (2 ^ m), g n = ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  omega

set_option maxRecDepth 2048 in
/-- The narrowed large odd-part count at a given exponent suffices once
the four smaller odd-part budgets are available there. -/
theorem cumulative_at_of_powerUpperBound_257_and_narrowed_large_odd_part_of_nine_fifteen
    {C m : ℕ} (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) (hm : 262 ≤ m)
    (hsolvable : 8 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m))
    (hnonsolvable : 4 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ g (2 ^ m))
    (hlarge : NarrowedLargeOddPartRemainderAt m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hlargeBudget : 64 * C ≤ 2 ^ m :=
    (show 64 * C ≤ 2 ^ 10 from Nat.mul_le_mul_left _ hC).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hlargeM : 56 * 257 ≤ 55 * m := by omega
  have hlarge' := large_odd_part_bound_at_of_narrowed_remainder hpower
    (by omega : 256 ≤ m) hlargeM hlargeBudget hlarge
  have hthree := oddPartThreeBound_from_262_of_powerUpperBound hpower le_rfl hC m hm
  have hsmall : ∀ D ≤ 16, smallPrimeTailCutoff 257 D = 262 := by decide +kernel
  have hsmall' := smallPrimeOddPartBound_of_powerUpperBound hpower m
    ((hsmall C hC).trans_le hm)
  have hsum := sum_oddPart_ne_one_le m
  exact cumulative_at_of_powerUpperBound_257_and_odd_budgets hpower hC (by omega) (by omega)

/-- From exponent 262, the effective power bound and the narrowed large
odd-part remainder at that exponent give the strict comparison. -/
theorem cumulative_at_of_powerUpperBound_257_and_narrowed_large_odd_part {C m : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) (hm : 262 ≤ m)
    (hlarge : NarrowedLargeOddPartRemainderAt m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hsolvable := solvableNineFifteenBound_of_powerUpperBound_257 hpower hC m hm
  have hnonsolvable := nonsolvableNineFifteenBound_261_of_powerUpperBound hpower le_rfl hC m (by omega)
  exact cumulative_at_of_powerUpperBound_257_and_narrowed_large_odd_part_of_nine_fifteen hpower hC
    hm hsolvable hnonsolvable hlarge

private theorem cumulative_before_262_of_bounded_residual {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenResidualBoundBefore 262) :
    FiniteCumulative 262 :=
  finiteCumulative_before_of_truncated_power_table (by decide) hearly hpower (power_rate_at_257 C hC)
    hU hpowers hodd hmixed

/-- In the range from exponent 11 through 330, the mixed-even remainder is
required below 262 and the narrowed large odd-part remainder from 262. -/
theorem finiteCumulative_331_of_bounded_residuals {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenResidualBoundBefore 262)
    (hlarge : ∀ m, 262 ≤ m → m < 331 → NarrowedLargeOddPartRemainderAt m) :
    FiniteCumulative 331 := by
  intro m hm11 hm331
  by_cases hm : m < 262
  · exact cumulative_before_262_of_bounded_residual hearly hpower hC hU hpowers hodd hmixed m hm11 hm
  · exact cumulative_at_of_powerUpperBound_257_and_narrowed_large_odd_part
      hpower hC (by omega) (hlarge m (by omega) hm331)

/-- The strict comparison from exponent seven requires the mixed-even
remainder only from exponent 49 through 261. -/
theorem erdos_1160_sum_from_seven_of_bounded_residuals (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenResidualBoundBefore 262) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : NarrowedLargeOddPartRemainderBound 262) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  have hearly := finiteCumulative_49_of_count_budgets hhorn hpowers hodd hmid
  intro m hm7
  by_cases hm : 262 ≤ m
  · exact cumulative_at_of_powerUpperBound_257_and_narrowed_large_odd_part hpower le_rfl hm (hlarge m hm)
  · by_cases hm10 : m ≤ 10
    · exact cumulative_of_horn hhorn hm7 hm10
    · exact cumulative_before_262_of_bounded_residual hearly hpower le_rfl hU hpowers hodd hmixed m
        (by omega) (by omega)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_bounded_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_bounded_residuals
