module

public import Erdos1160.LargeOddPartAfterPrimeCubes
public import Erdos1160.LargeOddPartAfterPrimeFourths
public import Erdos1160.SolvableLargeOddPartClasses

import Erdos1160.SolvableLargeOddPartStrictTail
import all Erdos1160.CumulativeFiniteResidualCounts

/-!
# The large odd-part remainder after counting the solvable groups
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The remainder after the solvable classes at odd parts at least
thirty-three and the previously counted strict-tail families. -/
abbrev StrictLargeOddPartRemainderAfterSolvableAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesWithAt HasNormalSylowTwoComplementOrSolvable
    (fun n => oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The narrowed large odd-part estimate at every exponent from the cutoff. -/
def StrictLargeOddPartRemainderAfterSolvableBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → StrictLargeOddPartRemainderAfterSolvableAt m

/-- The solvable and prime-power counts give the large odd-part comparison
above exponent 255. -/
theorem large_odd_part_bound_at_of_strict_remainder_after_solvable {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hother : StrictLargeOddPartRemainderAfterSolvableAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hM : 10 * 56 ≤ 7 * m := by omega
  have hbudget128 : 128 * 16 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ m)
  have hbudget64 : 64 * 16 ≤ 2 ^ m := (by decide : 64 * 16 ≤ 128 * 16).trans hbudget128
  have hsolvable := mul_sum_large_odd_part_solvable_le_at_strict_cutoff hpower
    hm (by decide : 56 ≤ 184) hbudget128
  have hclasses := mul_sum_large_solvable_complement_or_solvable_classes_le hpower
    hm (by omega) hbudget64 hsolvable
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_with
    HasNormalSylowTwoComplementOrSolvable (fun _ _ h => Or.inl (Or.inl h.to_solvable))
    (fun n => oddPart n = 27 ∨ PrimeFourthOddPartOrder n)
    hpower hm hM hbudget64 hclasses ?_ hother
  intro n _ hn hs
  rcases hs with h27 | ⟨p, hp, hp5, hodd⟩
  · have heq : 2 ^ n.factorization 2 * 27 = n := h27 ▸ two_pow_mul_oddPart n
    simp only [h27]
    rw [← heq]
    exact mul_odd_part_twenty_seven_order_le hpower hm hM hbudget64 (heq.symm ▸ hn)
      (gWith_odd_part_twenty_seven_residual_le _)
  · have heq : 2 ^ n.factorization 2 * p ^ 4 = n := hodd ▸ two_pow_mul_oddPart n
    simp only [hodd]
    rw [← heq]
    exact mul_prime_fourth_residual_order_count_le hpower hm hM hbudget64 hp hp5 (heq.symm ▸ hn)

/-- Strict comparisons through exponent 48 and the residual counts give
the cumulative comparison with the large odd-part solvable classes counted
above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_solvable {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : StrictLargeOddPartRemainderAfterSolvableBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank (fun hpower _ m hm =>
      large_odd_part_bound_at_of_strict_remainder_after_solvable hpower (hT.trans hm) (hlarge m hm))

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_solvable
