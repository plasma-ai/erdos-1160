module

public import Erdos1160.FifteenCharacterExclusions
public import Erdos1160.FifteenZeroFactorInventory
public import Erdos1160.FivePrimeFactorSimpleCensus
public import Erdos1160.IntervalFactorBounds
public import Erdos1160.IntervalSimpleActions
public import Erdos1160.IntervalSimpleDivisors
public import Erdos1160.SingleSimpleSocleClassBudget
public import Erdos1160.SolvableChiefPointwise

import all Erdos1160.SolvableChiefPointwise
import Erdos1160.SixFactorBinarySieve

/-!
# Counting radical quotients with simple socle

If no product of two possible simple orders divides the index of the solvable
radical, the quotient has only one simple factor in its socle. We can then use
the counts and automorphism bounds for individual factors below the
fifteenth power of two, even when the quotient itself has larger order.
-/

@[expose] public section

open Finset

namespace Erdos1160

open SeedFifteen

/-- Orders left by the Sylow tests, the short factor lists and the individual
exclusions. Order sixty is included in the socle count. -/
structure SocleOrder (s : ℕ) : Prop where
  sylow : s = 60 ∨ PossibleSimpleOrder s
  five : s.primeFactorsList.length = 5 → s ∈ fiveFactorSimpleCandidates
  six : s.primeFactorsList.length = 6 → ¬ 16 ∣ s
  divisor : ¬ ExcludedByDivisorTest s
  inventory : s ∉ zeroFactorInventory
  character : s ∉ characterExclusions
  action : ¬ ExcludedBySimpleAction s
  positive : 0 < gWith (fun G => IsSimpleGroup G) s

theorem socleOrder_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) : SocleOrder (Nat.card G) := by
  refine ⟨or_iff_not_imp_left.mpr (possible_of_simple_ne_sixty G hns),
    mem_fiveFactorSimpleCandidates_of_simple G hns,
    not_sixteen_dvd_of_nonsolvable_simple_length_six G hns,
    excludedByDivisorTest_false G hns, zeroFactorInventory_false G hns, ?_, ?_, ?_⟩
  · intro hc
    exact false_of_empty_count (fun H => IsSimpleGroup H)
      (simple_zero_of_character_exclusion hc).le G rfl inferInstance
  · intro ha
    exact false_of_empty_count (fun H => IsSimpleGroup H)
      (simple_zero_of_action_exclusion ha).le G rfl inferInstance
  · exact Nat.pos_of_ne_zero fun h => false_of_empty_count (fun H => IsSimpleGroup H)
      h.le G rfl inferInstance

/-- A list of possible socle orders at index `d` suffices if no pair can
occur and the total class count fits the local bound. -/
structure SingleSocleBound (d : ℕ) (S : Finset ℕ) : Prop where
  cover : ∀ s, s ∣ d → SocleOrder s → s ∈ S
  pair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ d
  known : S ⊆ intervalFactorOrders
  count : ((∑ s ∈ S, intervalFactorCap s *
    (intervalAutCap s / s) ^ (d / s).primeFactorsList.length : ℕ) : ℝ) ≤
      (d : ℝ) ^ 2 * 2 ^ chiefCubic (d.factorization 2) (oddOrderThreeMass d)
        (oddOrderOtherMass (oddPart d)) / 4

theorem SingleSocleBound.radical_free_le {d : ℕ} {S : Finset ℕ} (h : SingleSocleBound d S)
    (hd : 1 < d) :
    (gWith (fun G => solvableRadical G = ⊥) d : ℝ) ≤
      (d : ℝ) ^ 2 * 2 ^ chiefCubic (d.factorization 2) (oddOrderThreeMass d)
        (oddOrderOtherMass (oddPart d)) / 4 := by
  refine le_trans (Nat.cast_le.mpr (radical_free_le_single_simple_socle_cost hd S
    intervalAutCap intervalFactorCap ?_ h.pair ?_ ?_)) h.count
  · intro G hi hns hg
    let : IsSimpleGroup G := hi
    exact h.cover _ hg (socleOrder_of_simple G hns)
  · intro G hi hna hg
    exact (interval_factor_bounds (h.known hg)).1 G hi hna rfl
  · intro s hs
    exact (interval_factor_bounds (h.known hs)).2

/-- For the cubic estimate, it suffices to test the divisors above 1024
with at least three distinct prime factors. -/
theorem pointwise_of_single_socle_bounds {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (h : ∀ d, d ∣ n → 1024 < d → 2 < d.primeFactors.card → ∃ S, SingleSocleBound d S) :
    g n ≤ g (2 ^ m) := by
  have hbound := radical_quotient_count_le_of_large_orders (fun _ => True)
    (fun _ _ _ => Iff.rfl) hn (by
      intro d hd hgt hp
      obtain ⟨S, hS⟩ := h d hd hgt hp
      simpa only [and_true] using hS.radical_free_le (by omega))
  simpa only [gWith, HasSolvableRadicalQuotientIn, and_true, g] using
    pointwise_of_log_cubic _ hn hnm hm ha hs hbound

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_single_socle_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_single_socle_bounds
