module

public import Erdos1160.LargeOddPartAfterSolvableAndTwentyOne
public import Erdos1160.StrictLargeOddPartAfterSmallPermutation

/-!
# The strict remainder after counting odd part twenty-one and small permutation actions
-/

public section

open Finset

namespace Erdos1160

/-- The remaining orders and classes after the odd-part-twenty-one and
small permutation counts fit in seven sixty-fourths of the dyadic count. -/
@[expose] def StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt (m : ℕ) : Prop :=
  StrictLargeOddPartAfterSmallPermutationWithAt
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The strict comparison with the reduced odd-part remainder and the
effective 2-group bound. -/
theorem erdos_1160_sum_from_seven_of_smallPermutation_and_twenty_one_remainder {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hlarge : ∀ m, T ≤ m → StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_powerUpperBound_56_and_large_odd_part hT hT' hsmall hodd
    hearly hU hpower hmixed (fun m hm =>
      large_odd_part_bound_at_of_strict_remainder_after_solvable_and_twenty_one hpower
        (hT.trans hm) (strictLargeOddPartRemainderAfterPrimeCubesWithAt_of_smallPermutation
          (hT.trans hm) (hlarge m hm)))

end Erdos1160

/--
info: 'Erdos1160.erdos_1160_sum_from_seven_of_smallPermutation_and_twenty_one_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_smallPermutation_and_twenty_one_remainder
