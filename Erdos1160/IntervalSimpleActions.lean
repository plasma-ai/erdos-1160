module

public import Erdos1160.KleinExclusions
public import Erdos1160.PrimeSquareDegree

import all Erdos1160.KleinExclusions
import Erdos1160.FifteenOrder31360Simple
import Erdos1160.FifteenPrimeSuccessorSimpleCounts
import Erdos1160.Order21600Simple
import Erdos1160.Order28224Quotient
import Erdos1160.Order28800Simple
import Erdos1160.Order32400Simple

/-!
# Exclusions for simple factors of larger orders

A faithful permutation action on at most one point is impossible. Apply the
degree tests to subgroups containing a Sylow subgroup and to intersections
of Sylow subgroups of prime-square order. When the Sylow two-subgroups have
order four, the involution section gives a further test.
-/

@[expose] public section

open Finset

namespace Erdos1160

open SeedFifteen

/-- The three general tests and six individual exclusions from the preceding interval. -/
def ExcludedBySimpleAction (n : ℕ) : Prop :=
  (∃ p ∈ n.primeFactors, SylowDegreeTest n p 1) ∨
  (∃ p ∈ n.primeFactors, let m := n / p ^ 2
    n = p ^ 2 * m ∧ ¬ p ∣ m ∧ 1 < m ∧ PrimeSquareDegreeTest n p m 1) ∨
  (n = 4 * (n / 4) ∧ 1 < n / 4 ∧ ¬ 2 ∣ n / 4 ∧
    Klein.sectionTest (n / 4) (fun _ _ => true) = false) ∨
  n ∈ ({21600, 24360, 28224, 28800, 31360, 32400} : Finset ℕ)

instance (n : ℕ) : Decidable (ExcludedBySimpleAction n) := by
  unfold ExcludedBySimpleAction
  infer_instance

theorem simple_zero_of_action_exclusion {n : ℕ} (h : ExcludedBySimpleAction n) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  rcases h with ht | ⟨p, hp, hn, hm, hm₁, ht⟩ | ⟨hn, hm, ho, ht⟩ | hx
  · exact simple_zero_of_sylow_degree_test ht
  · exact simple_zero_of_prime_square_degree_test (Nat.prime_of_mem_primeFactors hp) hn hm hm₁ ht
  · exact klein_zero hm ho hn ht
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order21600.simple_21600_eq_zero
  · exact gWith_order24360_simple_eq_zero
  · exact Order28224.simple_28224_eq_zero
  · exact Order28800.simple_28800_eq_zero
  · exact simple_zero_31360
  · exact Order32400.simple_32400_eq_zero

end Erdos1160

/-- info: 'Erdos1160.simple_zero_of_action_exclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_zero_of_action_exclusion
