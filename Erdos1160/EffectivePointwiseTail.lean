module

public import Erdos1160.BoundedOddPartPointwiseBudget
public import Erdos1160.LargeOddPartPrescribedSylow
public import Erdos1160.SmallOddPartPointwiseJoin
public import Erdos1160.UniformBoundedOddPart

/-! # A numerical cutoff for the pointwise comparison -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The faithful coset action gives an unconditional per-order bound whenever
the quadratic gap at the endpoint pays for the odd quotient catalogue. -/
theorem weighted_g_le_g_two_pow_of_bounded_odd_quotient {n m Q : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 25023 ≤ m)
    (hlarge : 33 ≤ oddPart n) (hQ : oddPart n ≤ Q)
    (hbudget : 9 * (Q + (boundedBinaryCoreQuotientBits Q).sqrt + 3) + 6 ≤ m) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  have he := two_pow_mul_oddPart n
  have h := weighted_g_le_g_two_pow_of_quotient_bits (he.trans_le hnm) hlarge hm
    (by omega : 9 * (oddPart n + (boundedBinaryCoreQuotientBits Q).sqrt + 3) + 6 ≤ m)
    (g_bounded_odd_part_le_quotient_bits (odd_oddPart hn.ne') hQ)
  rwa [he] at h

/-- At the explicit small-odd-part cutoff, every odd part through 949
satisfies the original pointwise comparison without a census hypothesis. -/
theorem g_le_g_two_pow_of_odd_part_le_949 {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 35740 ≤ m) (hQ : oddPart n ≤ 949) :
    g n ≤ g (2 ^ m) := by
  by_cases hsmall : oddPart n < 33
  · exact g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm hm hsmall
  · have hbudget := (by decide +kernel :
      9 * (949 + (boundedBinaryCoreQuotientBits 949).sqrt + 3) + 6 ≤ 35740).trans hm
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
      (weighted_g_le_g_two_pow_of_bounded_odd_quotient hn hnm (by omega) (le_of_not_gt hsmall) hQ hbudget)

/-- Odd parts from thirty-three through `2^90` satisfy the weighted comparison
unconditionally from exponent `2^97`. -/
theorem weighted_g_le_g_two_pow_of_odd_part_le_two_pow_ninety {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 2 ^ 97 ≤ m)
    (hlarge : 33 ≤ oddPart n) (hQ : oddPart n ≤ 2 ^ 90) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  apply weighted_g_le_g_two_pow_of_bounded_odd_quotient hn hnm
    ((by decide : 25023 ≤ 2 ^ 97).trans hm) hlarge hQ
  exact (by decide +kernel :
    9 * (2 ^ 90 + (boundedBinaryCoreQuotientBits (2 ^ 90)).sqrt + 3) + 6 ≤ 2 ^ 97).trans hm

/-- The radical-free census and the bounded coset catalogue together control
every odd part of at least thirty-three beyond the stated numerical cutoff. -/
theorem weighted_g_le_g_two_pow_of_radical_free_census
    (hcensus : RadicalFreeGroupCountBound) {n m : ℕ} (hn : 0 < n) (hnm : n < 2 ^ m)
    (hm : 2 ^ 97 ≤ m) (hq : 33 ≤ oddPart n) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  by_cases hbounded : oddPart n ≤ 2 ^ 90
  · exact weighted_g_le_g_two_pow_of_odd_part_le_two_pow_ninety hn hnm.le hm hq hbounded
  · exact weighted_g_le_g_two_pow_of_large_odd_part hcensus
      ((by decide : 25205 ≤ 2 ^ 97).trans hm) hn hnm (le_of_not_ge hbounded)

/-- Under the radical-free census the original pointwise inequality holds
for all positive orders once the exponent reaches `2^97`. -/
theorem pointwise_of_radical_free_census_of_two_pow_ninety_seven_le
    (hcensus : RadicalFreeGroupCountBound) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 2 ^ 97 ≤ m) : g n ≤ g (2 ^ m) := by
  by_cases hq : oddPart n < 33
  · exact g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm ((by decide : 35740 ≤ 2 ^ 97).trans hm) hq
  · have hlt : n < 2 ^ m := hnm.lt_of_ne fun h => by
      rw [h, oddPart_two_pow] at hq
      omega
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
      (weighted_g_le_g_two_pow_of_radical_free_census hcensus hn hlt hm (le_of_not_gt hq))

end Erdos1160

/-- info: 'Erdos1160.weighted_g_le_g_two_pow_of_odd_part_le_two_pow_ninety' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_g_le_g_two_pow_of_odd_part_le_two_pow_ninety

/-- info: 'Erdos1160.pointwise_of_radical_free_census_of_two_pow_ninety_seven_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_radical_free_census_of_two_pow_ninety_seven_le
