module

public import Erdos1160.BinaryCoreRadicalSmallQuotient
public import Erdos1160.BinaryPartProductSocle
public import Erdos1160.SimpleCensusOddPartBounds

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The binary-heavy allowance from estimates on simple groups
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance binaryHeavySimpleCensusTailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The simple-type census and the two outer automorphism estimates suffice
for the entire binary-heavy range with large odd part. -/
theorem mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤ oddPart (Nat.card H) ^ 2) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2, g n) ≤
      g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  have hterm (n : ℕ) (hn : n ∈ S) : g n ≤ gWith (HasSmallBinaryCoreQuotientAt n) n := by
    have hn0 : 0 < n := by
      have hmem := (mem_Ico.mp (mem_filter.mp hn).1).1
      omega
    have hg : g n = gWith (fun _ => True) n := by simp [g, gWith]
    rw [hg]
    apply Higman.gWith_le_of_order_cover
    intro G hG _
    let T : Sylow 2 G := default
    let Q := G ⧸ T.normalCore
    let D := FiniteGrp.of (Q ⧸ solvableRadical Q)
    have hD := binaryPartAtMostOddSquare_of_simple_component_bounds hFactor D
      (quotient_solvableRadical_no_solvable_normal_subgroup Q)
    exact hasSmallBinaryCoreQuotientAt_of_radical_quotient hn0 hG T hD
  exact (Nat.mul_le_mul_left L (sum_le_sum hterm)).trans
    (mul_sum_binary_heavy_small_core_classes_le_of_power_cutoff hpower hM hbudget
      (fun _ hn => g_le_mul_chiefFactorEnvelope_of_simple_type_census hn hOuter hCensus))

/-- The simple-group count at the original cutoff. -/
theorem mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 1001)
    (hm : 1400 ≤ m) (hbudget : L * C ≤ 2 ^ m)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤ oddPart (Nat.card H) ^ 2) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2, g n) ≤
      g (2 ^ m) :=
  mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at hpower
    ((show M ≤ 5 * m / 7 + 2 by omega).trans (le_max_right _ _)) hbudget hOuter hCensus hFactor

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds

/-- info: 'Erdos1160.mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at
