module

public import Erdos1160.OddPartTwoPrimesWeightedTail

import Mathlib.Order.Filter.Finite

/-!
# Eventual bounds for a bounded range of prime-times-prime-power odd parts
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Odd parts at least thirty-two of the form `r * p ^ v`, with distinct odd
primes `r < p`. -/
def OddPrimeTimesPrimePower (q : ℕ) : Prop :=
  32 ≤ q ∧ ∃ r p v : ℕ, r.Prime ∧ p.Prime ∧ r ≠ 2 ∧ r < p ∧ q = r * p ^ v

/-- The odd part is a prime times a prime power in the specified range. -/
abbrev BoundedOddPartPrimeTimesPrimePower (Q n : ℕ) : Prop :=
  oddPart n ≤ Q ∧ OddPrimeTimesPrimePower (oddPart n)

open Classical in
/-- For a fixed bounded range, the single-odd-part estimates combine to
give any fixed share of the dyadic count eventually. -/
theorem eventually_mul_sum_bounded_odd_prime_times_prime_power_le {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q L : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartPrimeTimesPrimePower Q n,
        g n) ≤ g (2 ^ m) := by
  let S := (range (Q + 1)).filter OddPrimeTimesPrimePower
  have hper : ∀ᶠ m : ℕ in atTop, ∀ q ∈ S,
      (S.card + 1) * L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, g n) ≤ g (2 ^ m) := by
    apply (eventually_all_finset S).2
    intro q hq
    obtain ⟨hq32, r, p, v, hr, hp, hr2, hrp, hqp⟩ := (mem_filter.mp hq).2
    exact eventually_mul_sum_odd_prime_times_prime_power_le hpower hr hp hr2 hrp
      hqp hq32 ((S.card + 1) * L)
  filter_upwards [hper] with m hm
  have hpartition : (∑ q ∈ S, ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, g n) =
      ∑ n ∈ Ico 1 (2 ^ m) with BoundedOddPartPrimeTimesPrimePower Q n, g n := by
    rw [sum_fiberwise_eq_sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp only [S, BoundedOddPartPrimeTimesPrimePower, mem_filter, mem_range, Nat.lt_succ_iff]
  apply Nat.le_of_mul_le_mul_left (c := S.card + 1) _ (Nat.succ_pos _)
  calc
    _ = ∑ q ∈ S, (S.card + 1) * L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, g n) := by
      rw [← mul_sum, hpartition, Nat.mul_assoc]
    _ ≤ ∑ _q ∈ S, g (2 ^ m) := sum_le_sum fun q hq => hm q hq
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos1160

/--
info: 'Erdos1160.eventually_mul_sum_bounded_odd_prime_times_prime_power_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_bounded_odd_prime_times_prime_power_le
