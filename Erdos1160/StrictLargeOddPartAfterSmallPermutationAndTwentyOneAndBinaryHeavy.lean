module

public import Erdos1160.BinaryHeavySimpleCensusTail
public import Erdos1160.OddThirtyThreeWeightedTail
public import Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOne

import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
meta import Lean.Elab.Tactic.Omega

/-!
# The strict remainder after the large odd binary-heavy count
-/

public section

open Finset

namespace Erdos1160

private abbrev strictHighOddBinaryHeavy (m n : ℕ) : Prop :=
  165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2

private theorem strictFilteredOddCount_le {m : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ Ico 1 (2 ^ m)) (P : ℕ → Prop) [DecidablePred P]
    (hcount : 64 * (∑ n ∈ (Ico 1 (2 ^ m)).filter P, g n) ≤ g (2 ^ m)) :
    64 * (∑ n ∈ s.filter P, gWith (strictSmallPermutationRemainderClass m n) n) ≤
      g (2 ^ m) := by
  have hfilter : s.filter P ⊆ (Ico 1 (2 ^ m)).filter P := by
    intro n hn
    obtain ⟨hs, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hsub hs, hp⟩
  have hclasses (n : ℕ) : gWith (strictSmallPermutationRemainderClass m n) n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  have hsum : (∑ n ∈ s.filter P, gWith (strictSmallPermutationRemainderClass m n) n) ≤
      ∑ n ∈ (Ico 1 (2 ^ m)).filter P, g n :=
    (sum_le_sum fun n _ => hclasses n).trans (sum_le_sum_of_subset hfilter)
  exact (Nat.mul_le_mul_left 64 hsum).trans hcount

open Classical in
/-- The strict remainder after the small permutation, odd-part-twenty-one
and large odd binary-heavy counts has six parts in sixty-four available. -/
def StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavyAt (m : ℕ) : Prop :=
  64 * (∑ n ∈ (strictSmallPermutationOrders
      (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
        (fun n => ¬ strictHighOddBinaryHeavy m n),
      gWith (strictSmallPermutationRemainderClass m n) n) ≤ 6 * g (2 ^ m)

/-- The large odd binary-heavy count restores the seventh part of the strict
remainder allowance from the simple-type census and outer bounds. -/
theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_binaryHeavy {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤ oddPart (Nat.card H) ^ 2)
    (hother : StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavyAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m := by
  classical
  let s := strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m
  let high := strictHighOddBinaryHeavy m
  let f (n : ℕ) := gWith (strictSmallPermutationRemainderClass m n) n
  have hsub : s ⊆ Ico 1 (2 ^ m) := by
    intro n hn
    simp only [s, strictSmallPermutationOrders, mem_filter] at hn
    exact hn.1
  have hbudget : 64 * 16 ≤ 2 ^ m := by
    change 2 ^ 10 ≤ 2 ^ m
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcount : 64 * (∑ n ∈ (Ico 1 (2 ^ m)).filter high, g n) ≤ g (2 ^ m) :=
    mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at hpower
      ((by decide : 56 ≤ 417).trans (le_max_left _ _)) hbudget hOuter hCensus hFactor
  have hheavy : 64 * (∑ n ∈ s.filter high, f n) ≤ g (2 ^ m) :=
    strictFilteredOddCount_le hsub high hcount
  have hsplit : (∑ n ∈ s.filter high, f n) + (∑ n ∈ s.filter (fun n => ¬ high n), f n) =
      ∑ n ∈ s, f n := sum_filter_add_sum_filter_not s high f
  change 64 * (∑ n ∈ s.filter (fun n => ¬ high n), f n) ≤ 6 * g (2 ^ m) at hother
  change 64 * (∑ n ∈ s, f n) ≤ 7 * g (2 ^ m)
  omega

open Classical in
/-- After counting odd part thirty-three, the strict remainder has five
parts in sixty-four of the dyadic count available. -/
def StrictLargeOddPartAfterThirtyThreeAndBinaryHeavyAt (m : ℕ) : Prop :=
  64 * (∑ n ∈ ((strictSmallPermutationOrders
      (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
        (fun n => ¬ strictHighOddBinaryHeavy m n)).filter (fun n => oddPart n ≠ 33),
      gWith (strictSmallPermutationRemainderClass m n) n) ≤ 5 * g (2 ^ m)

/-- The odd-part-thirty-three count restores one part of the strict remainder allowance. -/
theorem strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThree {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hother : StrictLargeOddPartAfterThirtyThreeAndBinaryHeavyAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavyAt m := by
  classical
  let s := (strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
      (fun n => ¬ strictHighOddBinaryHeavy m n)
  let p (n : ℕ) := oddPart n = 33
  let f (n : ℕ) := gWith (strictSmallPermutationRemainderClass m n) n
  have hsub : s ⊆ Ico 1 (2 ^ m) := by
    intro n hn
    simp only [s, strictSmallPermutationOrders, mem_filter] at hn
    exact hn.1.1
  have h33 : 64 * (∑ n ∈ s.filter p, f n) ≤ g (2 ^ m) :=
    strictFilteredOddCount_le hsub p (mul_sum_odd_thirty_three_le_from_256 hpower hm)
  have hsplit : (∑ n ∈ s.filter p, f n) + (∑ n ∈ s.filter (fun n => ¬ p n), f n) =
      ∑ n ∈ s, f n := sum_filter_add_sum_filter_not s p f
  change 64 * (∑ n ∈ s.filter (fun n => ¬ p n), f n) ≤ 5 * g (2 ^ m) at hother
  change 64 * (∑ n ∈ s, f n) ≤ 6 * g (2 ^ m)
  omega

open Classical in
/-- After counting odd parts thirty-three and thirty-five, the strict
remainder has five parts in sixty-four of the dyadic count available. -/
def StrictLargeOddPartAfterThirtyThreeAndThirtyFiveAndBinaryHeavyAt (m : ℕ) : Prop :=
  64 * (∑ n ∈ ((strictSmallPermutationOrders
      (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
        (fun n => ¬ strictHighOddBinaryHeavy m n)).filter (fun n => ¬ (oddPart n = 33 ∨ oddPart n = 35)),
      gWith (strictSmallPermutationRemainderClass m n) n) ≤ 5 * g (2 ^ m)

/-- Odd parts thirty-three and thirty-five together fit the existing one-part
allowance in the strict remainder. -/
theorem strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThreeOrThirtyFive {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hother : StrictLargeOddPartAfterThirtyThreeAndThirtyFiveAndBinaryHeavyAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavyAt m := by
  classical
  let s := (strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
      (fun n => ¬ strictHighOddBinaryHeavy m n)
  let p (n : ℕ) := oddPart n = 33 ∨ oddPart n = 35
  let f (n : ℕ) := gWith (strictSmallPermutationRemainderClass m n) n
  have hsub : s ⊆ Ico 1 (2 ^ m) := by
    intro n hn
    simp only [s, strictSmallPermutationOrders, mem_filter] at hn
    exact hn.1.1
  have hcount : 64 * (∑ n ∈ (Ico 1 (2 ^ m)).filter p, g n) ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_right _ (by decide : 64 ≤ 128)).trans
      (mul_sum_odd_thirty_three_or_thirty_five_le_from_256 hpower hm)
  have hsmall : 64 * (∑ n ∈ s.filter p, f n) ≤ g (2 ^ m) :=
    strictFilteredOddCount_le hsub p hcount
  have hsplit : (∑ n ∈ s.filter p, f n) + (∑ n ∈ s.filter (fun n => ¬ p n), f n) =
      ∑ n ∈ s, f n := sum_filter_add_sum_filter_not s p f
  change 64 * (∑ n ∈ s.filter (fun n => ¬ p n), f n) ≤ 5 * g (2 ^ m) at hother
  change 64 * (∑ n ∈ s, f n) ≤ 6 * g (2 ^ m)
  omega

end Erdos1160

/--
info: 'Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_binaryHeavy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_binaryHeavy

/-- info: 'Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThree

/--
info: 'Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThreeOrThirtyFive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_thirtyThreeOrThirtyFive
