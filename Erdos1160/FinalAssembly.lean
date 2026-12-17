module

public import Erdos1160.CumulativeEight
public import Erdos1160.CumulativeFifteen
public import Erdos1160.CumulativeFourteen
public import Erdos1160.CumulativeNine
public import Erdos1160.CumulativeRestricted
public import Erdos1160.CumulativeTen
public import Erdos1160.CumulativeThirteen
public import Erdos1160.CumulativeTwelve
public import Erdos1160.FiveFactorPointwise
public import Erdos1160.FourFactorPointwise
public import Erdos1160.FourTimesOddPointwise
public import Erdos1160.HigmanBound
public import Erdos1160.Hypotheses
public import Erdos1160.JointFiniteSeedAfter1512
public import Erdos1160.OddNormalSubgroupPointwise
public import Erdos1160.PointwiseEight
public import Erdos1160.PointwiseFive
public import Erdos1160.PointwiseFour
public import Erdos1160.PointwiseNine
public import Erdos1160.PointwiseSeven
public import Erdos1160.PointwiseSix
public import Erdos1160.PowerMonotone
public import Erdos1160.RadicalPointwiseTail
public import Erdos1160.Reduction
public import Erdos1160.SimpleChiefPointwise
public import Erdos1160.SmallValues
public import Erdos1160.Statement
public import Erdos1160.StrictSevenFull
public import Erdos1160.WrittenProofInputs

/-!
# Assembly of Erdős Problem 1160: group counts below powers of two

The pointwise bounds combine the finite comparisons with the chief factor
and normal subgroup estimates. The unrestricted comparison uses the four
inputs from the written proof.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- `g n ≤ g (2 * n)` for every `n`, and the inequality is strict for positive even `n`. -/
theorem erdos_1160_two_mul_proved :
    ∀ n : ℕ, g n ≤ g (2 * n) ∧ (0 < n → 2 ∣ n → g n < g (2 * n)) :=
  fun n => ⟨g_le_g_two_mul n, g_lt_g_two_mul⟩

/-- `g (2^r) < g (2^s)` whenever `r < s` and `s ≥ 2`. -/
theorem erdos_1160_two_pow_lt_proved : ∀ r s : ℕ, r < s → 2 ≤ s → g (2 ^ r) < g (2 ^ s) :=
  fun _ _ hrs hs => g_pow_strictMono hrs hs

/-- **Higman's lower bound.** `g(2^n) ≥ 2^(2n³/27 - 4n²/9 + 2n/9 - 2)` for every `n ≥ 7`. -/
theorem erdos_1160_higman_proved : ∀ n : ℕ, 7 ≤ n →
    (2 : ℝ) ^ ((2 : ℝ) / 27 * n ^ 3 - 4 / 9 * n ^ 2 + 2 / 9 * n - 2) ≤ g (2 ^ n) :=
  fun _ hn => higman_lower_bound hn

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 2`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_two_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 2 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_two hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 4`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_four_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 4 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_four hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 5`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_five_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 5 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_five hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 6`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_six_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 6 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_six hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 7`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_seven_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 7 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_seven hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 8`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_eight_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 8 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_eight hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 9`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_nine_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 9 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_nine hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 11`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_eleven_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 11 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_eleven hn hnm hm

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 12`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_twelve_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 12 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_fourteen hn hnm (hm.trans (by decide))

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 13`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_thirteen_proved :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 13 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_fourteen hn hnm (hm.trans (by decide))

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 14`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_fourteen_proved :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 14 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_fourteen hn hnm hm

/-- For `1 ≤ n ≤ 2^m`, `g n ≤ g (2^m)` if `n` is divisible by neither `8` nor `12`. -/
theorem erdos_1160_of_not_eight_or_twelve_dvd_proved :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → ¬ 8 ∣ n → ¬ 12 ∣ n → g n ≤ g (2 ^ m) :=
  fun _ _ _ hnm h₈ h₁₂ => g_le_g_two_pow_of_not_eight_or_twelve_dvd h₈ h₁₂ hnm

/-- For `1 ≤ n ≤ 2^m`, `g n ≤ g (2^m)` if `n` has at most five prime factors, counted with
multiplicity. -/
theorem erdos_1160_of_primeFactorsList_length_le_five_proved :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → n.primeFactorsList.length ≤ 5 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hΩ => g_le_g_two_pow_of_primeFactorsList_length_le_five hn hnm hΩ

/-- If `p` is a prime greater than `2^a` and `2^a * p ≤ 2^m`, then `g (2^a * p) ≤ g (2^m)`. -/
theorem erdos_1160_two_pow_mul_prime_proved :
    ∀ a p m : ℕ, p.Prime → 2 ^ a < p → 2 ^ a * p ≤ 2 ^ m → g (2 ^ a * p) ≤ g (2 ^ m) :=
  fun _ _ _ hp hlarge hnm => g_two_pow_mul_prime_le_g_two_pow_of_two_pow_lt hp hlarge hnm

/-- If `1 ≤ n < 2^15`, then `g n < g (2^15)`. -/
theorem erdos_1160_fifteen_strict_proved : ∀ n : ℕ, 0 < n → n < 2 ^ 15 → g n < g (2 ^ 15) :=
  fun _ hn hlt => FiniteRange.pointwise_fifteen_strict hn hlt

/-- For `1 ≤ n < 2^15`, the number of nonsimple groups of order `n` up to isomorphism
is strictly less than `g (2^15)`. -/
theorem erdos_1160_nonsimple_fifteen_proved : ∀ n : ℕ, 0 < n → n < 2 ^ 15 →
    gWith (fun G => ¬ IsSimpleGroup G) n < g (2 ^ 15) :=
  fun _ hn hlt => FiniteRange.nonsimple_pointwise_fifteen_lt hn hlt

/-- If `1 ≤ n ≤ 2^m` and `m ≤ 15`, then `g n ≤ g (2^m)`. -/
theorem erdos_1160_of_le_fifteen_proved :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → m ≤ 15 → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm hm => pointwise_le_fifteen hn hnm hm

/-- For `1 ≤ n ≤ 2^m`, the comparison holds if none of `12`, `32`, `56` and `80` divides `n`. -/
theorem erdos_1160_of_not_dvd_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m →
    ¬ 12 ∣ n → ¬ 32 ∣ n → ¬ 56 ∣ n → ¬ 80 ∣ n → g n ≤ g (2 ^ m) :=
  fun _ _ _ hnm => pointwise_of_not_dvd hnm

/-- For solvable groups put `a = v₂(n)`. The comparison holds if `m ≤ 15`, `m ≥ 35740`,
`4a + 16 ≤ 3m`, or both `m ≥ 27` and `4a + 12 ≤ 3m`. -/
theorem erdos_1160_solvable_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m →
    (m ≤ 15 ∨ 35740 ≤ m ∨ 4 * n.factorization 2 + 16 ≤ 3 * m ∨
      27 ≤ m ∧ 4 * n.factorization 2 + 12 ≤ 3 * m) →
    gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) :=
  fun _ _ hn hnm => solvable_pointwise_of_range hn hnm

/-- If `n` has at most two distinct prime divisors and `a = v₂(n)`, the comparison holds
if `m ≤ 15`, `m ≥ 35740`, `4a + 16 ≤ 3m`, or both `m ≥ 27` and `4a + 12 ≤ 3m`. -/
theorem erdos_1160_of_two_prime_divisors_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m →
    n.primeFactors.card ≤ 2 →
    (m ≤ 15 ∨ 35740 ≤ m ∨ 4 * n.factorization 2 + 16 ≤ 3 * m ∨
      27 ≤ m ∧ 4 * n.factorization 2 + 12 ≤ 3 * m) → g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm => pointwise_of_two_prime_divisors hn hnm

/-- From exponent 35740, the strict comparison holds below the cutoff when
seven times the odd part of `n` is at most `m * m.log2`. -/
theorem erdos_1160_of_bounded_odd_part_proved : ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    35740 ≤ m → 7 * (n / 2 ^ n.factorization 2) ≤ m * m.log2 → g n < g (2 ^ m) :=
  fun _ _ hn hlt => pointwise_lt_of_marked_odd_part hn hlt

/-- For `m ≥ 35740` the strict cumulative comparison counts all solvable groups and
all nonsolvable groups whose orders have odd part `q` with `7q ≤ m * m.log2`. -/
theorem cumulative_solvable_and_bounded_odd_part_proved : ∀ m : ℕ, 35740 ≤ m →
    (∑ n ∈ Ico 1 (2 ^ m), if 7 * (n / 2 ^ n.factorization 2) ≤ m * m.log2 then g n
      else gWith (fun G => Group.IsSolvable G) n) < g (2 ^ m) :=
  fun _ => cumulative_solvable_and_marked

/-- For `2^a q ≤ 2^m` with `q` odd and coprime to each `2^i - 1` for `1 ≤ i ≤ a`,
the comparison holds if `m ≤ 15`, `m ≥ 35740`, `4a + 16 ≤ 3m`, both `m ≥ 27` and
`4a + 12 ≤ 3m`, or both `a + 12 ≤ m` and `6a + 22 ≤ 5m`. -/
theorem erdos_1160_of_coprime_proved : ∀ a q m : ℕ, Odd q → 2 ^ a * q ≤ 2 ^ m →
    (∀ i, 1 ≤ i → i ≤ a → q.Coprime (2 ^ i - 1)) →
    (m ≤ 15 ∨ 35740 ≤ m ∨ 4 * a + 16 ≤ 3 * m ∨ 27 ≤ m ∧ 4 * a + 12 ≤ 3 * m ∨
      a + 12 ≤ m ∧ 6 * a + 22 ≤ 5 * m) → g (2 ^ a * q) ≤ g (2 ^ m) :=
  fun _ _ _ hq hnm => pointwise_of_coprime hq hnm

/-- For every `1 ≤ n ≤ 2^m`, groups of order `n` with a normal subgroup of odd order
and index at most 1024 contribute at most `g (2 ^ m)` isomorphism classes. -/
theorem erdos_1160_odd_normal_subgroup_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m →
    gWith HasOddNormalSubgroupOfSmallIndex n ≤ g (2 ^ m) :=
  fun _ _ hn hnm => odd_normal_subgroup_pointwise hn hnm

/-- For an odd prime `p` and `1 ≤ b ≤ 1024` prime to `p`, the comparison holds at
order `p^a b` if the only divisor of `b` congruent to one modulo `p` is one. -/
theorem erdos_1160_of_unique_odd_sylow_proved : ∀ p a b m : ℕ, p.Prime → Odd p → 0 < b →
    b ≤ 1024 → ¬ p ∣ b → (∀ d, d ∣ b → d ≡ 1 [MOD p] → d = 1) →
    p ^ a * b ≤ 2 ^ m → g (p ^ a * b) ≤ g (2 ^ m) :=
  fun _ _ _ _ hp ho hb hb' hpb hu hnm => pointwise_of_unique_odd_sylow hp ho hb hb' hpb hu hnm

/-- For an odd prime `p` and `1 ≤ b ≤ 1024` with `b < p`, the comparison holds at order `p^a b`. -/
theorem erdos_1160_of_odd_prime_power_proved : ∀ p a b m : ℕ, p.Prime → Odd p → 0 < b →
    b ≤ 1024 → b < p → p ^ a * b ≤ 2 ^ m → g (p ^ a * b) ≤ g (2 ^ m) :=
  fun _ _ _ _ hp ho hb hb' hbp hnm => pointwise_of_odd_prime_power hp ho hb hb' hbp hnm

/-- For `m ≥ 16` put `a = v₂(n)`. Assume `4a + 12 ≤ 3m` and, if `m < 27`, `4a + 16 ≤ 3m`.
It suffices that nonabelian simple groups of order dividing `n` have at most two
generators and at most fifteen isomorphism types per order. -/
theorem erdos_1160_of_simple_census_proved : ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → 16 ≤ m →
    4 * n.factorization 2 + 12 ≤ 3 * m → (m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) →
    (∀ H : FiniteGrp.{0}, Nat.card H ∣ n → IsSimpleGroup H → ¬ IsMulCommutative H →
      Group.rank H ≤ 2) →
    (∀ s, s ∣ n → gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) →
    g n ≤ g (2 ^ m) :=
  fun _ _ hn hnm => pointwise_of_simple_census hn hnm

/-- From exponent 35740, two generators and at most fifteen isomorphism types
per order for nonabelian simple groups suffice for the pointwise comparison. -/
theorem erdos_1160_tail_of_simple_census_proved :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Group.rank H ≤ 2) →
    (∀ s, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) →
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → 35740 ≤ m → g n ≤ g (2 ^ m) :=
  fun hr hc _ _ => pointwise_of_radical_free_count (radical_free_count_of_simple_census hr hc)

/-- From exponent 35740, two generators and at most fifteen isomorphism types
per order for nonabelian simple groups suffice for the strict cumulative comparison. -/
theorem cumulative_tail_of_simple_census_proved :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Group.rank H ≤ 2) →
    (∀ s, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) →
    ∀ m : ℕ, 35740 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  fun hr hc _ => cumulative_of_radical_free_count (radical_free_count_of_simple_census hr hc)

/-- The sum of `g(n)` over `1 ≤ n < 2^15` is strictly less than `g(2^15)`. -/
theorem cumulative_fifteen_lt_proved : ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) :=
  FiniteRange.cumulative_fifteen_strict

/-- The sections of the written proof that Lean does not check give `g n ≤ g (2^m)` for all
natural `n` and `m` with `1 ≤ n ≤ 2^m`. They are the interval comparisons at `16` through `18`
and `19` through `32`, the three interval bounds for exponents `33` through `330`, each applied
to its stated odd-part range, and the five bounds for orders with nontrivial odd part from
`m = 331`. Lean proves every exponent up to `15`. -/
theorem erdos_1160_of_written_proof_proved (hsmall : PointwiseSixteenToEighteen)
    (hscreen : PointwiseNineteenToThirtyTwo) (hmiddle : MiddleBounds) (hodd : OddPartBounds 331) :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) := by
  intro n m hn hnm
  by_cases h331 : 331 ≤ m
  · exact pointwise_tail hodd h331 hn hnm
  apply pointwise_of_interval_orders hn hnm
  intro k hk hkm h
  by_cases h18 : k ≤ 18
  · exact hsmall k hk h18 n h
  by_cases h32 : k ≤ 32
  · exact hscreen k (by omega) h32 n h
  exact pointwise_of_middleBounds hmiddle (by omega) (by omega) h

end Erdos1160
