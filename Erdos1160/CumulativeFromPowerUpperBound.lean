module

public import Erdos1160.LargeOddPartAfterSolvable

import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FiniteTailJoinFrom256
import Erdos1160.TernaryRankPresentationCount

/-!
# The cumulative comparison using an effective 2-group bound
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- An effective bound starting at group order `2 ^ 55` leaves only the
quarter-bit rows from exponent 47 to 54 in the finite comparison. -/
theorem erdos_1160_sum_from_seven_of_powerUpperBound_56_and_large_odd_part {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hlarge : LargeOddPartBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hpowers : OddPrimePowerHigmanBound :=
    oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved
  have hodd' := mixedOddOrderCountBoundBelow_of_nonsolvable_counts hodd
  have hmixed' : FiniteMixedEvenResidualBoundBefore T := fun m hm hmT =>
    finiteMixedEvenResidualAt_of_uncovered hpower (hmixed m hm hmT)
  have hfinite := finiteCumulative_before_of_truncated_power_table_and_finite_odd_envelope
    hT' hearly hpower (by decide +kernel) hU hpowers hodd' hmixed'
  intro m hm7
  by_cases hm : T ≤ m
  · have hm256 := hT.trans hm
    exact cumulative_at_of_powerUpperBound_56_and_large_odd_part hpower hm256
      (hlarge m hm)
  · by_cases hm10 : m ≤ 10
    · exact hsmall m hm7 hm10
    · exact hfinite m (by omega) (by omega)

/-- The strict remainder after the solvable classes suffices for the
effective 2-group comparison. -/
theorem erdos_1160_sum_from_seven_of_powerUpperBound_56 {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hlarge : StrictLargeOddPartRemainderAfterSolvableBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_powerUpperBound_56_and_large_odd_part hT hT' hsmall hodd
    hearly hU hpower hmixed (fun m hm =>
      large_odd_part_bound_at_of_strict_remainder_after_solvable hpower (hT.trans hm) (hlarge m hm))

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_powerUpperBound_56' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_powerUpperBound_56
