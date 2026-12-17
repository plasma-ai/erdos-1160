module

import Erdos1160.AbelianCount
import Erdos1160.Cancellation
import Erdos1160.Classes
import Erdos1160.CumulativeReductions
import Erdos1160.DyadicPowers
import Erdos1160.EventualSixFactorSolution
import Erdos1160.EventualTwentySevenRemainder
import Erdos1160.FiniteDyadicRefinedTable
import Erdos1160.FiniteOddOrderTheoremCount
import Erdos1160.HigmanBound
import Erdos1160.HigmanSimsPowerUpperBound
import Erdos1160.HornTable
import Erdos1160.Hypotheses
import Erdos1160.LargeOddPartAfterTwentySeven
import Erdos1160.PointwiseReductions
import Erdos1160.PowerMonotone
import Erdos1160.PowerSplit
import Erdos1160.PrimeSquareRemainderRemoval
import Erdos1160.Reduction
import Erdos1160.SmallExponents
import Erdos1160.SmallValues
import Solution

/-!
# Statement checks for Erdős Problem 1160

This file compares `g` with a local copy of the Formal Conjectures definition and tests small
orders. The guards check the axiom lists of the compared theorems and the four-input theorem.
They report mismatches and stay silent on success. This file is outside every Lake target.
Run it after building, from the repository root, with
`lake env lean scripts/StatementCheck.lean`.
-/

open Erdos1160 Filter Finset

/-! The definition below follows
[Formal Conjectures, Erdős Problem 1160](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1160.lean).
Copyright 2026 The Formal Conjectures Authors, under the Apache License 2.0.
-/

namespace Benchmark

private noncomputable def g (n : ℕ) : ℕ :=
  (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard

/-- The counting function is the one in Formal Conjectures. -/
example : Benchmark.g = Erdos1160.g := rfl

end Benchmark

/-! ## The definition is not vacuous -/

example : g 0 = 0 := g_zero

example : g 1 = 1 := g_one

example : g 5 = 1 := g_prime Nat.prime_five

example : 2 ≤ g 4 := two_le_g_four

/-- A deliberately wrong variant fails: `g` is not monotone, since `g 5 < g 4`. -/
example : ¬ ∀ n, g n ≤ g (n + 1) := fun h => by
  have h4 := two_le_g_four
  have h5 := h 4
  rw [show (4 + 1 : ℕ) = 5 from rfl, g_prime (p := 5) Nat.prime_five] at h5
  omega

/-- Horn's table agrees with the values proved above. -/
example : hornCount 1 = 1 ∧ hornCount 4 = 2 ∧ hornCount 5 = 1 ∧ hornCount 1021 = 1 := by
  decide +kernel

/-- Under Horn's counts the strict cumulative comparison fails at `m = 6`, so the range
`m ≥ 7` in the cumulative target cannot be extended downward. -/
example (hhorn : HornCounts) : g (2 ^ 6) < ∑ n ∈ Ico 1 (2 ^ 6), g n := by
  have hsum := sum_Ico_eq_sum_take (g_eq_getD hhorn) 63 (by decide +kernel)
  rw [show (2 ^ 6 : ℕ) = 63 + 1 from rfl, hsum, g_eq_getD hhorn 64 (by norm_num)
    (by decide +kernel)]
  decide +kernel

/-- The Higman bound in the hypotheses' notation holds from every cutoff `M ≥ 7`. -/
example : HigmanLowerBound 331 := higmanLowerBound (by norm_num)

/-- The fixed-dimension Higman bounds quoted in the written proof at orders 4096, 16384,
32768 and 65536, from the exact orders of the general linear groups. -/
example : 2 ^ 66 < g (2 ^ 12) := two_pow_lt_g_of_count 7 5 66 (by decide +kernel)

example : 2 ^ 122 < g (2 ^ 14) := two_pow_lt_g_of_count 9 5 122 (by decide +kernel)

example : 2 ^ 156 < g (2 ^ 15) := two_pow_lt_g_of_count 9 6 156 (by decide +kernel)

example : 2 ^ 197 < g (2 ^ 16) := two_pow_lt_g_of_count 10 6 197 (by decide +kernel)

/-- The written proof's constants `M = 331` and `C = 4` satisfy the tail condition. -/
example : ∀ k, 331 ≤ k + 1 → 8 * (4 + 1) * (k + 1) < 2 ^ k := fun k hk => by
  have := forty_mul_lt_two_pow (k := k) (by omega)
  omega

/-- The cumulative finite range implies the pointwise finite range, so the cumulative inputs
also give the problem's pointwise statement. -/
example (M : ℕ) (hhorn : HornCounts) (hfinite : FiniteCumulative M) (hodd : OddPartBounds M) :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) :=
  erdos_1160_of_inputs M hhorn (finitePointwise_of_finiteCumulative hfinite) hodd

/-- The strict cumulative comparison at order 128. -/
example : ∑ n ∈ Ico 1 (2 ^ 7), g n < g (2 ^ 7) := cumulative_seven

/-- The strict cumulative comparison at order 256. -/
example : ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) := cumulative_eight

/-- The strict cumulative comparison at order 512. -/
example : ∑ n ∈ Ico 1 (2 ^ 9), g n < g (2 ^ 9) := cumulative_nine_lt

/-- The strict cumulative comparison at order 1024. -/
example : ∑ n ∈ Ico 1 (2 ^ 10), g n < g (2 ^ 10) := cumulative_ten_lt

/-- The strict cumulative comparison at order 2048. -/
example : ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) := cumulative_eleven_lt

/-- The strict cumulative comparison at order 4096. -/
example : ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12) := cumulative_twelve_lt

/-- The strict cumulative comparison at order 8192. -/
example : ∑ n ∈ Ico 1 (2 ^ 13), g n < g (2 ^ 13) := cumulative_thirteen_lt

/-- The strict cumulative comparison at order 16384. -/
example : ∑ n ∈ Ico 1 (2 ^ 14), g n < g (2 ^ 14) := cumulative_fourteen_lt

/-- The strict cumulative comparison at order 32768. -/
example : ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := cumulative_fifteen_lt

/-- The pointwise comparison through exponent twelve. -/
example : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 12 → g n ≤ g (2 ^ m) := erdos_1160_of_le_twelve

/-- The pointwise comparison through exponent fourteen. -/
example : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 14 → g n ≤ g (2 ^ m) := erdos_1160_of_le_fourteen

/-- The pointwise comparison through exponent fifteen. -/
example : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 15 → g n ≤ g (2 ^ m) := erdos_1160_of_le_fifteen

/-- The strict pointwise comparison below order 32768. -/
example : ∀ n : ℕ, 0 < n → n < 2 ^ 15 → g n < g (2 ^ 15) := erdos_1160_fifteen_strict

/-! ## Axioms -/

/-- info: 'Erdos1160.directFactorCancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.directFactorCancellation

/-- info: 'Erdos1160.erdos_1160_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_two_mul

/-- info: 'Erdos1160.erdos_1160_two_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_two_pow_lt

/-- info: 'Erdos1160.erdos_1160_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_higman

/-- info: 'Erdos1160.dyadic_powers_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.dyadic_powers_lt

/-- info: 'Erdos1160.gWith_abelian_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_le

/-- info: 'Erdos1160.powerUpperBound_of_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_of_nonabelian

/-- info: 'Erdos1160.erdos_1160_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_two

/-- info: 'Erdos1160.erdos_1160_of_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_four

/-- info: 'Erdos1160.erdos_1160_of_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_five

/-- info: 'Erdos1160.erdos_1160_of_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_six

/-- info: 'Erdos1160.erdos_1160_of_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_seven

/-- info: 'Erdos1160.erdos_1160_of_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_eight

/-- info: 'Erdos1160.erdos_1160_of_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_nine

/-- info: 'Erdos1160.erdos_1160_of_le_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_eleven

/-- info: 'Erdos1160.erdos_1160_of_le_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_twelve

/-- info: 'Erdos1160.erdos_1160_of_le_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_thirteen

/-- info: 'Erdos1160.erdos_1160_of_le_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_fourteen

/-- info: 'Erdos1160.erdos_1160_of_not_eight_or_twelve_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_not_eight_or_twelve_dvd

/-- info: 'Erdos1160.erdos_1160_of_primeFactorsList_length_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_primeFactorsList_length_le_five

/-- info: 'Erdos1160.erdos_1160_two_pow_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_two_pow_mul_prime

/-- info: 'Erdos1160.cumulative_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_seven

/-- info: 'Erdos1160.cumulative_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eight

/-- info: 'Erdos1160.cumulative_nine_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_nine_lt

/-- info: 'Erdos1160.cumulative_ten_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_lt

/-- info: 'Erdos1160.cumulative_eleven_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_lt

/-- info: 'Erdos1160.cumulative_twelve_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_lt

/-- info: 'Erdos1160.cumulative_thirteen_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_thirteen_lt

/-- info: 'Erdos1160.cumulative_fourteen_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_fourteen_lt

/-- info: 'Erdos1160.erdos_1160_of_sum_from_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_sum_from_seven

/-- info: 'Erdos1160.erdos_1160_sum_before_331_of_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_before_331_of_count_bounds

/-- info: 'Erdos1160.erdos_1160_sum_before_331_of_ternary_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_before_331_of_ternary_remainder

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_remaining_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_remaining_counts

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_remaining_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_remaining_counts

/-- info: 'Erdos1160.erdos_1160_sum_lt_of_remaining_rank_and_large_odd_part_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_lt_of_remaining_rank_and_large_odd_part_counts

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_remaining_rank_and_large_odd_part_counts

/-- info: 'Erdos1160.finiteNonsolvableOddCountBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteNonsolvableOddCountBound

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_and_wide_core_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_and_wide_core_remainders

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_and_terminal_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_and_terminal_remainders

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_and_terminal_permutation_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_and_terminal_permutation_remainders

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_and_six_factor_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_and_six_factor_remainders

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_nonbinary_rank_and_rank_normalizer_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_nonbinary_rank_and_rank_normalizer_remainders

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_frattini_rank_and_rank_normalizer_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_frattini_rank_and_rank_normalizer_remainders

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_two_first_excess_and_rank_normalizer_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_two_first_excess_and_rank_normalizer_remainders

/-- info: 'Erdos1160.powerUpperBound_effective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_effective

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_rank_normalizer_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_rank_normalizer_remainder

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_remaining_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_remaining_counts

/--
info: 'Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_squares' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_squares

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_refined_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_refined_residual_rows

/--
info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_twenty_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_twenty_seven

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_twenty_seven

/-- info: 'Erdos1160.erdos_1160_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_inputs

/-- info: 'Erdos1160.erdos_1160_fifteen_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_fifteen_strict

/-- info: 'Erdos1160.erdos_1160_nonsimple_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_nonsimple_fifteen

/-- info: 'Erdos1160.erdos_1160_of_le_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_le_fifteen

/-- info: 'Erdos1160.erdos_1160_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_not_dvd

/-- info: 'Erdos1160.erdos_1160_solvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_solvable

/-- info: 'Erdos1160.erdos_1160_of_two_prime_divisors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_two_prime_divisors

/-- info: 'Erdos1160.erdos_1160_of_bounded_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_bounded_odd_part

/-- info: 'Erdos1160.cumulative_solvable_and_bounded_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_solvable_and_bounded_odd_part

/-- info: 'Erdos1160.erdos_1160_of_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_coprime

/-- info: 'Erdos1160.erdos_1160_odd_normal_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_odd_normal_subgroup

/-- info: 'Erdos1160.erdos_1160_of_unique_odd_sylow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_unique_odd_sylow

/-- info: 'Erdos1160.erdos_1160_of_odd_prime_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_odd_prime_power

/-- info: 'Erdos1160.erdos_1160_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_simple_census

/-- info: 'Erdos1160.erdos_1160_tail_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_tail_of_simple_census

/-- info: 'Erdos1160.cumulative_tail_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_tail_of_simple_census

/-- info: 'Erdos1160.cumulative_fifteen_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_fifteen_lt

/-- info: 'Erdos1160.erdos_1160_of_written_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_of_written_proof

/-- info: 'Erdos1160.erdos_1160_sum_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_of_inputs

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_inputs

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_inputs

/-- info: 'Erdos1160.classes_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.classes_finite

/-- info: 'Erdos1160.g_pow_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_pow_mono

/-- info: 'Erdos1160.two_le_g_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_le_g_four
