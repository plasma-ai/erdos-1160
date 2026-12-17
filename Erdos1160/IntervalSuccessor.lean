module

public import Erdos1160.PrimeSuccessorCubicModels
public import Erdos1160.PrimeOrderPermutationImages
public import Erdos1160.SeedThirteenPrimeSocleDivisors

import all Erdos1160.SeedFourteenPrimeSuccessorExclusions
import Mathlib.Data.Nat.Choose.Factorization

/-!
# The action on a prime plus one Sylow subgroups

Suppose the Sylow subgroups have order `p` and their number must be `p + 1`.
In the faithful permutation action, the normalizer must lie in the even
affine group. When the order is less than `p²(p+1)`, a Sylow subgroup and
one involution outside its normalizer generate the group. Conjugate the
Sylow subgroup to a fixed one and count the possible involutions.
-/

@[expose] public section

namespace Erdos1160

open SeedThirteen SeedFourteen SeedFifteen

private theorem successor_factorial {p : ℕ} (hp : p.Prime) :
    (p + 1).factorial.factorization p = 1 := by
  have ht := hp.two_le
  have h : p + 1 < p ^ 2 := by nlinarith
  have hd : (p + 1) / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega) h)]
  simp [show Finset.Ico 1 2 = {1} by decide, hd]

def SuccessorTest (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < n ∧ 2 ∣ n ∧ n = p * (n / p) ∧ ¬ p ∣ n / p ∧
  n < p * (p + 1) * p ∧
  ∀ r ∈ socleFactoredDivisors (n / p), primeSylowIncidenceConditions 3 n p r → r = p + 1

instance (n p : ℕ) : Decidable (SuccessorTest n p) := by
  unfold SuccessorTest
  infer_instance

def successorCap (n p : ℕ) : ℕ :=
  if (n / (p + 1)) * 2 ∣ p * (p - 1) then primeOrderPermutationCount (p + 1) 2 else 0

theorem simple_le_successor {n p : ℕ} (h : SuccessorTest n p) :
    gWith (fun G => IsSimpleGroup G) n ≤ successorCap n p := by
  obtain ⟨hp, hn, h2, he, hna, hsmall, ht⟩ := h
  rw [socleFactoredDivisors_eq] at ht
  have hf := successor_factorial hp
  unfold successorCap
  split
  · exact (simple_le_involutions_of_prime_successor_cubic hp hn h2 he hna hf hsmall ht).trans
      (card_prime_order_permutations_le _ Nat.prime_two)
  · next hbad => exact (prime_successor_zero_of_certificate hp hn h2 he hna hf ht hbad).le

end Erdos1160

/-- info: 'Erdos1160.simple_le_successor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_le_successor
