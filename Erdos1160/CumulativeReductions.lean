module

public import Erdos1160.CombinedSocleRemainder
public import Erdos1160.CumulativeEight
public import Erdos1160.CumulativeNine
public import Erdos1160.CumulativeTen
public import Erdos1160.Definitions
public import Erdos1160.DyadicPowers
public import Erdos1160.FifteenTail
public import Erdos1160.FiniteFieldProjectiveRemainder
public import Erdos1160.FiniteNormalPrime
public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.FiniteOddOrderTheoremCount
public import Erdos1160.FiniteOddOrders
public import Erdos1160.FinitePrimePowerRemainder
public import Erdos1160.FiniteTailJoinKnownFamilies
public import Erdos1160.GeneratorRankSylowNormalizerRemainder
public import Erdos1160.HigmanSimsCommonFirstDepthUnion
public import Erdos1160.HigmanSimsFirstHeightUnion
public import Erdos1160.HigmanSimsFourthHeightRemainder
public import Erdos1160.HigmanSimsFrattiniRemainder
public import Erdos1160.HigmanSimsHighProjectionDepthUnion
public import Erdos1160.HigmanSimsLowRankRemainder
public import Erdos1160.HigmanSimsNonbinaryRemainder
public import Erdos1160.HigmanSimsOffCriticalBinaryUnion
public import Erdos1160.HigmanSimsPowerUpperBound
public import Erdos1160.HigmanSimsRawBreadthDepthUnion
public import Erdos1160.HigmanSimsRawBreadthPairsUnion
public import Erdos1160.HigmanSimsSingleExcessExhaustion
public import Erdos1160.HigmanSimsTerminalTwoWindow
public import Erdos1160.HigmanSimsTwoWedgeLeastCoreUnion
public import Erdos1160.HigmanSimsVariableWedgeLeastCoreUnion
public import Erdos1160.Hypotheses
public import Erdos1160.MiddleRangeAssembly
public import Erdos1160.MixedOddThreeFixedSquareEventual
public import Erdos1160.MixedOddThreeTotalBound
public import Erdos1160.NarrowedLargeOddPartRemainder
public import Erdos1160.NormalSylowTwoThreeTail
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.OddExtensionCostArithmetic
public import Erdos1160.PowerSplit
public import Erdos1160.ProjectiveProductSocleRemainder
public import Erdos1160.ProjectiveQuotientRemainder
public import Erdos1160.Reduction
public import Erdos1160.RefinedBounds
public import Erdos1160.SimsMiddleRankRemainder
public import Erdos1160.SimsTerminalMiddleRankRemainder
public import Erdos1160.SmallExponents
public import Erdos1160.SmallPrimeTail
public import Erdos1160.SolvableNineFifteenTail
public import Erdos1160.SolvableNineFifteenTailWeight
public import Erdos1160.StrictBinaryHeavyCatalogueRemainder
public import Erdos1160.StrictBinaryHeavyProductSocleRemainder
public import Erdos1160.StrictHighSixFactorRemainder
public import Erdos1160.StrictHighSocleExcessRemainder
public import Erdos1160.StrictHighTerminalFactorRemainder
public import Erdos1160.StrictHighTerminalPermutationRemainder
public import Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOne
public import Erdos1160.StrictSevenFull
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Conditional reductions of the cumulative comparisons

Each theorem below derives a cumulative comparison of `g(1) + ... + g(2^m - 1)` with `g(2^m)`,
strict or in the weak eventual form of Question 22.18, over a stated range of exponents `m`,
from named counting hypotheses. Verified group counts settle the strict comparisons from `7`
through `15`. A finite comparison covers exponents from `11` to `M - 1`, and the effective tail
covers the rest. The tail also bounds the smaller powers of two, using the Higman lower bound and
the abelian count, which Lean proves, and an effective bound on the nonabelian groups of order
`2^n`.
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The strict cumulative comparison from `m = 7` follows from Horn's counts, the finite
cumulative comparison from `m = 11` to `m = M - 1`, the five odd-part bounds, and a bound of
`C * 2^(J(n+1) - n)` on the nonabelian groups of order `2^n` from `m = M`, for any constant
with `8(C + 1)(k + 1) < 2^k` in the tail. Lean proves the abelian count and the Higman lower
bound that the tail also uses. The written proof takes `M = 331` and `C = 4`. -/
theorem erdos_1160_sum_of_inputs (M C : ℕ) (hM : 31 ≤ M) (hhorn : HornCounts)
    (hfinite : FiniteCumulative M) (hodd : OddPartBounds M) (hnonab : NonabelianPowerBound M C)
    (hC : ∀ k, M ≤ k + 1 → 8 * (C + 1) * (k + 1) < 2 ^ k) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm7
  by_cases h10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm7 h10
  by_cases hm : m < M
  · exact hfinite m (by omega) hm
  · exact cumulative_tail hodd (powerUpperBound_of_nonabelian hM hnonab) hC (by omega)
      (by omega)

/-- Horn's counts and the explicit count budgets imply the strict
cumulative comparison for every exponent from seven through 330. -/
theorem erdos_1160_sum_before_331_of_count_bounds (hhorn : HornCounts)
    (hpowers : OddPrimePowerCountBound) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts) (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm hm'
  by_cases h10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm h10
  · exact finiteCumulative_331_of_count_bounds hhorn hpowers hodd hmid hU hlate m (by omega) hm'

/-- The finite strict cumulative comparison uses only the exceptional ternary
powers in its prime-power count input. -/
theorem erdos_1160_sum_before_331_of_ternary_remainder (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts) (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm hm'
  by_cases h10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm h10
  · exact finiteCumulative_331_of_ternary_remainder hhorn hternary hodd hmid hU hlate m (by omega) hm'

/-- Odd-order solvability supplies the mixed odd count in the finite comparison. -/
theorem erdos_1160_sum_before_331_of_ternary_remainder_and_odd_solvability
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder)
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts) (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_before_331_of_ternary_remainder hhorn hternary
    (mixedOddOrderCountBound_of_relator_fibers hsolvable oddElementaryRelatorFiberBound) hmid hU hlate

/-- The finite comparison uses the effective power bound and the mixed odd count supplied by
odd-order solvability. The quarter-bit table ends below the power cutoff. -/
theorem erdos_1160_sum_before_331_of_truncated_power_table {M C : ℕ}
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder)
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hmid : MiddleCountBounds) (hpower : PowerUpperBound M C)
    (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1)) (hU : TwoGroupCountsBelow (M - 1))
    (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm hm'
  by_cases h10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm h10
  · have hodd := mixedOddOrderCountBound_of_relator_fibers hsolvable oddElementaryRelatorFiberBound
    exact finiteCumulative_331_of_ternary_remainder_and_truncated_power_table
      hhorn hternary hodd hmid hpower hC hU hlate m (by omega) hm'

/-- The finite comparison uses the count of nonsolvable odd groups at the
remaining orders below `2 ^ 330`. -/
theorem erdos_1160_sum_before_331_of_nonsolvable_odd_counts {M C : ℕ}
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder) (hodd : FiniteNonsolvableOddCountBound 330)
    (hmid : MiddleCountBounds) (hpower : PowerUpperBound M C)
    (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1)) (hU : TwoGroupCountsBelow (M - 1))
    (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm hm'
  by_cases h10 : m ≤ 10
  · exact cumulative_of_horn hhorn hm h10
  · exact finiteCumulative_331_of_nonsolvable_odd_counts hhorn hternary hodd hmid hpower hC hU hlate
      m (by omega) hm'

private theorem succ_mul_succ_le_two_pow {k : ℕ} (hk : 6 ≤ k) :
    (k + 1) * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hmul : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    calc
      (k + 1 + 1) * (k + 1 + 1) ≤ 2 * ((k + 1) * (k + 1)) := by nlinarith
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

/-- The first exponent in the strict cumulative comparison for these inputs. -/
def cumulativeComparisonCutoff (M C : ℕ) : ℕ :=
  max M (max 31 (8 * (C + 1) + 1))

/-- The odd-part and nonabelian power bounds imply the strict cumulative
comparison from a cutoff that can absorb any fixed constant. -/
theorem erdos_1160_sum_lt_of_inputs (M C : ℕ) (hodd : OddPartBounds M)
    (hnonab : NonabelianPowerBound M C) :
    ∀ m, cumulativeComparisonCutoff M C ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let K := cumulativeComparisonCutoff M C
  have hMK : M ≤ K := le_max_left _ _
  have hK31 : 31 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : 8 * (C + 1) + 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hoddK : OddPartBounds K :=
    ⟨fun m hm => hodd.three m (hMK.trans hm), fun m hm => hodd.smallPrime m (hMK.trans hm),
      fun m hm => hodd.solvable m (hMK.trans hm), fun m hm => hodd.nonsolvable m (hMK.trans hm),
      fun m hm => hodd.large m (hMK.trans hm)⟩
  have hpower := powerUpperBound_of_nonabelian hK31 (C := C) (fun n hn => hnonab n (hMK.trans hn))
  have hrate (k : ℕ) (hk : K ≤ k + 1) : 8 * (C + 1) * (k + 1) < 2 ^ k :=
    (Nat.mul_lt_mul_of_pos_right (show 8 * (C + 1) < k + 1 by omega) (by omega)).trans_le
      (succ_mul_succ_le_two_pow (by omega))
  exact fun m hm => cumulative_tail hoddK hpower hrate (by omega) hm

/-- The odd-part and nonabelian power bounds imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_inputs (M C : ℕ) (hodd : OddPartBounds M)
    (hnonab : NonabelianPowerBound M C) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  eventually_atTop.2 ⟨_, erdos_1160_sum_lt_of_inputs M C hodd hnonab⟩

/-- The same two counting bounds give the eventual form of Question 22.18. -/
theorem erdos_1160_variants_sum_of_inputs (M C : ℕ) (hodd : OddPartBounds M)
    (hnonab : NonabelianPowerBound M C) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  (erdos_1160_eventually_sum_lt_of_inputs M C hodd hnonab).mono fun _ hm => hm.le

/-- The common cutoff for the odd-part estimates used in the cumulative comparison. -/
def remainingOddPartAssemblyCutoff (M C T : ℕ) : ℕ :=
  let P := max 257 M
  let D := C + 7
  let N := max (P + 6) (max 132 (D + 7))
  let A := 32 * D * D
  let L := 32 * D
  let a := Nat.log 2 A + 1
  max T (max N (max 515 (max (smallPrimeTailCutoff P D)
    (max (solvableNineFifteenKernelWeightCutoff P D 25)
      (max ((56 * P + 54) / 55) (max (3 * a + 2) (Nat.log 2 L + 1)))))))

/-- The strict cumulative comparison follows from the remaining rank and odd-part counts
at the common cutoff of their effective estimates. -/
theorem erdos_1160_sum_lt_of_remaining_counts {M C T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound M C) (hodd : OddPartRemainders T) :
    ∀ m, cumulativeComparisonCutoff (remainingOddPartAssemblyCutoff M C T) (C + 6) ≤ m →
      ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let P := max 257 M
  have hP : 257 ≤ P := le_max_left _ _
  have hMP : M ≤ P := le_max_right _ _
  have hnonab := nonabelianPowerBound_of_middleRank hP (fun n hn => hrank n (hMP.trans hn))
  let D := C + 7
  have hpower : PowerUpperBound P D := powerUpperBound_of_nonabelian (by omega) hnonab
  let N := max (P + 6) (max 132 (D + 7))
  have hN : NonsolvableNineFifteenBound N := nonsolvableNineFifteenBound_of_powerUpperBound hpower
  let A := 32 * D * D
  let L := 32 * D
  let a := Nat.log 2 A + 1
  let K := remainingOddPartAssemblyCutoff M C T
  have hK : K = max T (max N (max 515 (max (smallPrimeTailCutoff P D)
    (max (solvableNineFifteenKernelWeightCutoff P D 25)
      (max ((56 * P + 54) / 55) (max (3 * a + 2) (Nat.log 2 L + 1))))))) := rfl
  have hTK : T ≤ K := by rw [hK]; omega
  have hoddK : OddPartRemainders K :=
    ⟨fun m hm => hodd.three m (hTK.trans hm), fun m hm => hodd.large m (hTK.trans hm)⟩
  have hthree : A * 3 ^ (K - 2) ≤ 4 ^ (K - 2) := by
    apply three_pow_budget_mono (k₀ := 3 * a) (by rw [hK]; omega)
    calc
      A * 3 ^ (3 * a) ≤ 2 ^ a * 3 ^ (3 * a) :=
        Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A).le
      _ = (2 * 3 ^ 3) ^ a := by rw [mul_pow, ← pow_mul]
      _ ≤ (4 ^ 3) ^ a := Nat.pow_le_pow_left (by decide) _
      _ = 4 ^ (3 * a) := (pow_mul _ _ _).symm
  have hlarge : L ≤ 2 ^ K :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le.trans
      (Nat.pow_le_pow_right (by decide) (by rw [hK]; omega))
  have hNK : N ≤ K := by rw [hK]; omega
  have hfifteen : NonsolvableNineFifteenBound K := fun m hm => hN m (hNK.trans hm)
  have hsmall : smallPrimeTailCutoff P D ≤ K := by rw [hK]; omega
  have hsolvable : solvableNineFifteenKernelWeightCutoff P D 25 ≤ K := by rw [hK]; omega
  have hPK : P ≤ K := by
    have hcut := hsmall
    simp only [smallPrimeTailCutoff, max_le_iff] at hcut
    omega
  have hbounds := oddPartBounds_of_remainders hpower (by rw [hK]; omega)
    hsmall hsolvable hthree (by rw [hK]; omega) hlarge hfifteen hoddK
  exact erdos_1160_sum_lt_of_inputs K (C + 6) hbounds
    (fun n hn => hnonab n (hPK.trans hn))

/-- The remaining rank and odd-part counts give the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_remaining_counts {M C T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound M C) (hodd : OddPartRemainders T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  eventually_atTop.2 ⟨_, erdos_1160_sum_lt_of_remaining_counts hrank hodd⟩

/-- An explicit cutoff that also absorbs the finite mixed odd-part-three prefix. -/
noncomputable def remainingRankAndLargeOddPartCutoff (M C T : ℕ) : ℕ :=
  let U := max T (mixedFixedSquareEventualCutoff (max 257 M) (C + 7))
  cumulativeComparisonCutoff (remainingOddPartAssemblyCutoff M C U) (C + 6)

/-- The strict cumulative comparison follows from the remaining nonabelian
rank count and the large odd-part count at the stated cutoff. -/
theorem erdos_1160_sum_lt_of_remaining_rank_and_large_odd_part_counts {M C T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound M C) (hlarge : LargeOddPartRemainderBound T) :
    ∀ m, remainingRankAndLargeOddPartCutoff M C T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let P := max 257 M
  have hP : 257 ≤ P := le_max_left _ _
  have hMP : M ≤ P := le_max_right _ _
  have hnonab := nonabelianPowerBound_of_middleRank hP (fun n hn => hrank n (hMP.trans hn))
  have hpower : PowerUpperBound P (C + 7) := powerUpperBound_of_nonabelian (by omega) hnonab
  let V := mixedFixedSquareEventualCutoff P (C + 7)
  let U := max T V
  have hthree := mixedOddPartThreeRemainderBound_of_powerUpperBound hpower
  have hodd : OddPartRemainders U :=
    ⟨fun m hm => hthree m ((le_max_right T V).trans hm),
      fun m hm => hlarge m ((le_max_left T V).trans hm)⟩
  exact erdos_1160_sum_lt_of_remaining_counts hrank hodd

/-- The effective rank and large odd-part counts imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts {M C T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound M C) (hlarge : LargeOddPartRemainderBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  eventually_atTop.2 ⟨_, erdos_1160_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank hlarge⟩

/-- The eventual comparison follows from the middle-rank and large odd-part
estimates on the complements of the proved Sims and quotient families. -/
theorem erdos_1160_eventually_sum_lt_of_sims_and_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterSimsProfileBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_simsProfile_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_and_small_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The Sims middle-rank remainder and the odd-part remainder after the residue-ring
and finite-field projective counts imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_sims_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterSimsProfileBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_simsProfile_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The terminal mixed middle-rank remainder and the finite-field projective remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_terminal_mixed_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterTerminalMixedBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_terminalMixed_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The terminal projection window from height two and the finite-field projective
remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_terminal_projection_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterTerminalProjectionBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_terminalProjection_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The middle-rank remainder after the common-first continuations and the
finite-field projective remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_common_first_depth_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterCommonFirstDepthBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_commonFirstDepth_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The middle-rank remainder after the mixed-depth count and the finite-field
projective remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_mixed_depth_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterMixedDepthBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_mixedDepth_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The middle-rank remainder after the raw breadth count and the finite-field
projective remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_raw_breadth_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterRawBreadthDepthBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_rawBreadthDepth_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The middle-rank remainder after the strict-pair breadth count and the finite-field
projective remainder imply the eventual strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_raw_breadth_pairs_and_finite_field_projective_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterRawBreadthPairsBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_rawBreadthPairs_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The two-wedge middle-rank count and the enlarged product-socle count reduce
the eventual strict comparison to the corresponding remaining families. -/
theorem erdos_1160_eventually_sum_lt_of_two_wedge_and_product_socle_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterTwoWedgeLeastCoreBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_twoWedgeLeastCore_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The variable-wedge middle-rank count and the product-socle count reduce
the eventual strict comparison to the corresponding remaining families. -/
theorem erdos_1160_eventually_sum_lt_of_variable_wedge_and_product_socle_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterVariableWedgeLeastCoreBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_variableWedgeLeastCore_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The count for binary profiles away from the critical rank and the product-socle count reduce
the eventual strict comparison to the corresponding remaining families. -/
theorem erdos_1160_eventually_sum_lt_of_off_critical_binary_and_product_socle_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterOffCriticalBinaryBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_offCriticalBinary_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The first-layer height estimate and the stronger Sylow census reduce
the eventual comparison to the remaining middle-rank and large odd-part families. -/
theorem erdos_1160_eventually_sum_lt_of_first_height_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterFirstHeightBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_firstHeight_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The ordered mixed-site count and the rank-normalizer census reduce the eventual
comparison to the remaining middle-rank and large odd-part families. -/
theorem erdos_1160_eventually_sum_lt_of_ordered_mixed_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterOrderedMixedBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_orderedMixed_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The fourth-height count and the rank-normalizer census reduce the eventual
comparison to the remaining middle-rank and large odd-part families. -/
theorem erdos_1160_eventually_sum_lt_of_fourth_height_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : NonabelianMiddleRankAfterFourthHeightBound M C) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_fourthHeight_remainder hrank
  have hnonab := nonabelianPowerBound_of_middleRank (le_max_left 257 M) hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans (le_max_left 257 M)) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The eventual comparison only needs a middle-rank estimate for the remaining
groups with non-elementary abelianization. -/
theorem erdos_1160_eventually_sum_lt_of_nonbinary_rank_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : ∀ n, M ≤ n + 1 → (gWith (fun G => LowRankMiddleRankRemainder n G ∧
      2 ^ Group.rank G < Nat.card (Abelianization G)) (2 ^ n) : ℝ) ≤
        C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_nonbinary_remainder hrank
  have hM : 257 ≤ max 60000000001 M := (by decide : 257 ≤ 60000000001).trans (le_max_left _ _)
  have hnonab := nonabelianPowerBound_of_middleRank hM hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans hM) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- With one extra bit in the abelianization, the middle-rank count only
needs the surviving groups in the Frattini rank window. -/
theorem erdos_1160_eventually_sum_lt_of_frattini_rank_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : ∀ n, M ≤ n + 1 → (gWith (fun G => FrattiniMiddleRankRemainder n G ∧
      2 ^ Group.rank G < Nat.card (Abelianization G) ∧
      (Nat.card (Abelianization G) = 2 ^ (Group.rank G + 1) →
        let d := Group.rank G
        let z := n - d
        5 * z < 3 * d ∧ ((d : ℝ) - 2 * z) ^ 4 < 2304 * (z : ℝ) ^ 3)) (2 ^ n) : ℝ) ≤
        C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_frattini_remainder hrank
  have hM : 257 ≤ max 60000000001 M := (by decide : 257 ≤ 60000000001).trans (le_max_left _ _)
  have hnonab := nonabelianPowerBound_of_middleRank hM hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans hM) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The middle-rank count only needs surviving groups whose abelianization
has more than twice the minimum order for their generating rank. -/
theorem erdos_1160_eventually_sum_lt_of_two_first_excess_and_rank_normalizer_remainders {M C : ℕ}
    (hrank : ∀ n, M ≤ n + 1 → (gWith (fun G => FrattiniMiddleRankRemainder n G ∧
      2 ^ (Group.rank G + 1) < Nat.card (Abelianization G)) (2 ^ n) : ℝ) ≤
        C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hrank' := nonabelianMiddleRankPowerBound_of_two_first_excess_remainder hrank
  have hM : 257 ≤ max 6000000000001 M := (by decide : 257 ≤ 6000000000001).trans (le_max_left _ _)
  have hnonab := nonabelianPowerBound_of_middleRank hM hrank'
  have hpower := powerUpperBound_of_nonabelian ((by decide : 31 ≤ 257).trans hM) hnonab
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    hpower Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts hrank' hT

/-- The effective 2-group count leaves only the large odd-part remainder. -/
theorem erdos_1160_eventually_sum_lt_of_rank_normalizer_remainder (Q : ℕ)
    (hodd : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  obtain ⟨T, hT⟩ := exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle
    powerUpperBound_effective Q hodd
  exact erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts
    nonabelianMiddleRankPowerBound_effective hT

/-- The strict comparison from seven uses the mixed socle count on both binary
ranges and only the surviving classes on the high odd binary-heavy rows. -/
theorem erdos_1160_sum_from_seven_of_mixed_socle_remainders {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterProductSocleAt m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_smallPermutation_and_twenty_one_remainder hT hT'
    ?_ hodd hearly hU hpower hmixed ?_
  · intro m hm hm'
    have h : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact cumulative_seven_proved
    · exact cumulative_eight_proved
    · exact cumulative_nine_lt_proved
    · exact cumulative_ten_lt_proved
  · intro m hm
    exact strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_mixed_socle_remainders
      (hT.trans hm) hpower (hhigh m hm) (hother m hm)

private theorem sum_from_seven_of_high_family_remainders (F : ℕ → ℕ → FiniteGrp.{0} → Prop) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hfamily : ∀ m, T ≤ m → 1024 * (∑ n ∈ Ico 1 (2 ^ m) with
      165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2, gWith (F m n) n) ≤ g (2 ^ m))
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterFamilyAt (F m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_smallPermutation_and_twenty_one_remainder hT hT'
    ?_ hodd hearly hU hpower hmixed ?_
  · intro m hm hm'
    have h : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact cumulative_seven_proved
    · exact cumulative_eight_proved
    · exact cumulative_nine_lt_proved
    · exact cumulative_ten_lt_proved
  · intro m hm
    exact strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders (F m)
      (hT.trans hm) hpower (hfamily m hm) (hhigh m hm) (hother m hm)

/-- The strict comparison from seven uses the smaller high binary-heavy remainder
from the matrix and permutation catalogues. -/
theorem erdos_1160_sum_from_seven_of_high_catalogue_remainders {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterCatalogueAt m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_from_seven_of_high_family_remainders (fun _ => highBinaryHeavyCatalogueClass) hT hT'
    hodd hearly hU hpower hmixed (fun _ hm => mul_sum_high_binary_heavy_catalogue_le (hT.trans hm) hpower)
    hhigh hother

/-- A rank bound for each height and factor order counts collective socles alongside the
two affordable terminal classes in the strict comparison from seven. -/
theorem erdos_1160_sum_from_seven_of_high_socle_excess_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterSocleExcessAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_from_seven_of_high_family_remainders (fun m => highBinaryHeavySocleExcessClass (a m) m) hT hT'
    hodd hearly hU hpower hmixed (fun m hm => mul_sum_high_binary_heavy_socle_excess_le (a m) (hT.trans hm) hpower)
    hhigh hother

/-- The strict comparison counts affordable radical quotients through the dyadic core cutoff. -/
theorem erdos_1160_sum_from_seven_of_high_wide_core_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterWideCoreAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_from_seven_of_high_family_remainders (fun m => highBinaryHeavyWideCoreClass (a m) m) hT hT'
    hodd hearly hU hpower hmixed (fun m hm => mul_sum_high_binary_heavy_wide_core_le (a m) (hT.trans hm) hpower)
    hhigh hother

/-- The odd-order theorem supplies the finite nonsolvable odd-order allowance. -/
theorem erdos_1160_sum_from_seven_of_finite_and_wide_core_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyAfterWideCoreAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_high_wide_core_remainders a hT hT'
    (finiteNonsolvableOddCountBound (T - 1)) hearly hU hpower hmixed hhigh hother

/-- In the strict comparison the high binary-heavy input is the explicit terminal-factor estimate. -/
theorem erdos_1160_sum_from_seven_of_finite_and_terminal_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighBinaryHeavyTerminalFactorsAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_and_wide_core_remainders a hT hT' hearly hU hpower hmixed
    (fun m hm => strictHighBinaryHeavyAfterWideCoreAt_iff_terminalFactors.mpr (hhigh m hm)) hother

/-- The high binary-heavy remainder excludes terminals covered by faithful permutation actions. -/
theorem erdos_1160_sum_from_seven_of_finite_and_terminal_permutation_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighAfterTerminalPermutationAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_from_seven_of_high_family_remainders (fun m => highBinaryHeavyTerminalPermutationClass (a m) m) hT hT'
    (finiteNonsolvableOddCountBound (T - 1)) hearly hU hpower hmixed
    (fun m hm => mul_sum_high_binary_heavy_terminal_permutation_le (a m) (hT.trans hm) hpower)
    (fun m hm => strictHighBinaryHeavyAfterFamilyAt_of_terminalPermutation (hhigh m hm)) hother

/-- Each remaining high terminal has a noncatalogue simple socle factor with at least six prime factors. -/
theorem erdos_1160_sum_from_seven_of_finite_and_six_factor_remainders (a : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hhigh : ∀ m, T ≤ m → StrictHighAfterSixFactorAt (a m) m)
    (hother : ∀ m, T ≤ m → StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_from_seven_of_high_family_remainders (fun m => highBinaryHeavySixFactorClass (a m) m) hT hT'
    (finiteNonsolvableOddCountBound (T - 1)) hearly hU hpower hmixed
    (fun m hm => mul_sum_high_binary_heavy_six_factor_le (a m) (hT.trans hm) hpower)
    (fun m hm => strictHighBinaryHeavyAfterFamilyAt_of_sixFactor (hhigh m hm)) hother

/-- At an effective power cutoff of 257 with constant at most 16, the
narrowed large odd-part count gives the cumulative comparison from
the greater of its cutoff and 264. -/
theorem erdos_1160_sum_lt_of_powerUpperBound_257_and_narrowed_large_odd_part {C T m : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) (hlarge : NarrowedLargeOddPartRemainderBound T)
    (hm : max 264 T ≤ m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let U := max 264 T
  have hU : 264 ≤ U := le_max_left _ _
  have hTU : T ≤ U := le_max_right _ _
  have hlargeBudget : 64 * C ≤ 2 ^ U :=
    (show 64 * C ≤ 2 ^ 10 from Nat.mul_le_mul_left 64 hC).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hsmall : ∀ D ≤ 16, smallPrimeTailCutoff 257 D = 262 := by decide +kernel
  have hsmallU : smallPrimeTailCutoff 257 C ≤ U := (hsmall C hC).trans_le (by omega)
  have hsolvable : solvableNineFifteenKernelWeightCutoff 257 C 25 ≤ U := by
    have hlog : Nat.clog 2 (128 * C) ≤ 11 :=
      Nat.clog_le_of_le_pow (show 128 * C ≤ 2 ^ 11 from Nat.mul_le_mul_left 128 hC)
    simp only [solvableNineFifteenKernelWeightCutoff, max_le_iff]
    omega
  have hfifteen : NonsolvableNineFifteenBound U := fun n hn =>
    nonsolvableNineFifteenBound_of_powerUpperBound hpower n (by omega)
  have hlargeU := largeOddPartBound_of_narrowed_remainder hpower (by omega : 256 ≤ U)
    (by omega) hlargeBudget (fun n hn => hlarge n (hTU.trans hn))
  have hodd : OddPartBounds U :=
    ⟨fun n hn => oddPartThreeBound_from_262_of_powerUpperBound hpower le_rfl hC n (by omega),
      fun n hn => smallPrimeOddPartBound_of_powerUpperBound hpower n (hsmallU.trans hn),
      fun n hn => solvableNineFifteenBound_of_powerUpperBound hpower n (hsolvable.trans hn),
      hfifteen, hlargeU⟩
  have hpower' : PowerUpperBound U C := fun n hn => hpower n (by omega)
  have hrate (k : ℕ) (hk : U ≤ k + 1) : 8 * C * (k + 1) < 2 ^ k :=
    (Nat.mul_lt_mul_of_pos_right (show 8 * C < k + 1 by omega) (by omega)).trans_le
      (succ_mul_succ_le_two_pow (by omega))
  exact cumulative_tail hodd hpower' hrate (by omega) hm

/-- The same effective power bound controls the finite dyadic terms and the
tail, so the finite and tail estimates join at exponent 331. -/
theorem erdos_1160_sum_from_seven_of_remaining_counts (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder)
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hlate : FiniteMixedEvenResidualBound) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : NarrowedLargeOddPartRemainderBound 331) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  intro m hm
  by_cases hfinite : m < 331
  · exact erdos_1160_sum_before_331_of_truncated_power_table hhorn hternary hsolvable
      hmid hpower (by decide +kernel) hU hlate m hm hfinite
  · exact erdos_1160_sum_lt_of_powerUpperBound_257_and_narrowed_large_odd_part
      hpower le_rfl hlarge (by omega)

/-- The remaining rank and odd-part counts imply the eventual comparison of Question 22.18. -/
theorem erdos_1160_variants_sum_of_remaining_counts {M C T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound M C) (hodd : OddPartRemainders T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  (erdos_1160_eventually_sum_lt_of_remaining_counts hrank hodd).mono fun _ hm => hm.le

end Erdos1160
