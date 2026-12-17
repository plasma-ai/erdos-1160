module

public import Erdos1160.AlternatingSimpleBinaryFactor
public import Erdos1160.ProjectiveLinearTwoBinaryTail

/-!
# The binary-heavy tail after covering alternating and projective linear groups
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The global census and the two outer bounds on all other simple
types suffice for the binary-heavy large-odd-part tail. -/
theorem mul_sum_binary_heavy_large_odd_le_of_other_simple_outer_bounds_at {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      ¬ IsProjectiveLinearTwoType H → ¬ IsAlternatingSimpleType H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      ¬ IsProjectiveLinearTwoType H → ¬ IsAlternatingSimpleType H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤
        oddPart (Nat.card H) ^ 2) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2, g n) ≤
      g (2 ^ m) := by
  refine mul_sum_binary_heavy_large_odd_le_of_non_psl_two_outer_bounds_at hpower hM hbudget ?_ hCensus ?_
  · intro H hs hn hp
    by_cases h : IsAlternatingSimpleType H
    · exact card_outer_le_sq_of_alternating_simple_type h
    · exact hOuter H hs hn hp h
  · intro H hs hn hp
    by_cases h : IsAlternatingSimpleType H
    · exact binary_factor_of_alternating_simple_type h
    · exact hFactor H hs hn hp h

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_heavy_large_odd_le_of_other_simple_outer_bounds_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_large_odd_le_of_other_simple_outer_bounds_at
