module

public import Erdos1160.CumulativeFromPowerUpperBound
public import Erdos1160.SmallPermutationRadicalQuotientTail

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.LargeOddPartAfterPrimeCubes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# The strict remainder after the binary-light small permutation count
-/

public section

open Finset

namespace Erdos1160

open Classical in
private noncomputable def strictSmallPermutationOrders (extra : ℕ → Prop) (m : ℕ) : Finset ℕ :=
  (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧
    ¬ PrimeSquareOddPartOrder n ∧ ¬ PrimeCubeOddPartOrder n ∧
    ¬ extra n

private def strictLargeOddPartClass (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoComplementOrSolvable (oddPart n) G ∧
    ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G

private abbrev smallPermutationRadicalClass :=
  HasSolvableRadicalQuotientIn HasSmallFaithfulPermutationAction

private def strictSmallPermutationRemainderClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  strictLargeOddPartClass n G ∧ ¬ (7 * n.factorization 2 ≤ 5 * m ∧ smallPermutationRadicalClass G)

/-- The strict remainder after removing the proved binary-light family has
seven parts in sixty-four of the dyadic count available. -/
def StrictLargeOddPartAfterSmallPermutationWithAt (extra : ℕ → Prop) (m : ℕ) : Prop :=
  64 * (∑ n ∈ strictSmallPermutationOrders extra m,
    gWith (strictSmallPermutationRemainderClass m n) n) ≤ 7 * g (2 ^ m)

/-- The strict remainder after the small permutation and prime-power counts. -/
def StrictLargeOddPartAfterSmallPermutationAt (m : ℕ) : Prop :=
  StrictLargeOddPartAfterSmallPermutationWithAt
    (fun n => oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The small permutation count supplies the reserved part of the strict allowance
independently of the other orders omitted from the remainder. -/
theorem strictLargeOddPartRemainderAfterPrimeCubesWithAt_of_smallPermutation
    {extra : ℕ → Prop} {m : ℕ} (hm : 256 ≤ m)
    (hother : StrictLargeOddPartAfterSmallPermutationWithAt extra m) :
    LargeOddPartRemainderAfterPrimeCubesWithAt HasNormalSylowTwoComplementOrSolvable extra m := by
  classical
  let s := strictSmallPermutationOrders extra m
  let f (n : ℕ) := gWith smallPermutationRadicalClass n
  let r (n : ℕ) := gWith (strictSmallPermutationRemainderClass m n) n
  let l (n : ℕ) := if 7 * n.factorization 2 ≤ 5 * m then f n else 0
  have hrow (n : ℕ) : gWith (strictLargeOddPartClass n) n ≤ r n + l n := by
    by_cases hn : 7 * n.factorization 2 ≤ 5 * m
    · let Q : Fin 2 → FiniteGrp.{0} → Prop :=
        ![strictSmallPermutationRemainderClass m n, smallPermutationRadicalClass]
      have h := Higman.gWith_le_sum_of_order_cover Q (n := n)
        (P := strictLargeOddPartClass n) (by
          intro G _ hG
          by_cases hs : smallPermutationRadicalClass G
          · exact ⟨1, hs⟩
          · exact ⟨0, hG, fun hh => hs hh.2⟩)
      simpa only [Q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, r, l,
        ite_eq_left hn, f] using h
    · have h := Higman.gWith_le_of_order_cover (n := n)
        (P := strictLargeOddPartClass n) (Q := strictSmallPermutationRemainderClass m n)
          (fun _ _ hG => ⟨hG, fun hh => hn hh.1⟩)
      simpa only [r, l, ite_eq_right hn, add_zero] using h
  have hsum : ∑ n ∈ s, gWith (strictLargeOddPartClass n) n ≤
      (∑ n ∈ s, r n) + ∑ n ∈ s, l n := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun n _ => hrow n
  have hsub : (s.filter fun n => 7 * n.factorization 2 ≤ 5 * m) ⊆
      ((Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m) := by
    intro n h
    obtain ⟨hs, hl⟩ := mem_filter.mp h
    obtain ⟨hi, ho⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hi, ho.1, hl⟩
  have hlight : 64 * (∑ n ∈ s, l n) ≤ g (2 ^ m) := by
    have h := sum_le_sum_of_subset hsub (f := f)
    rw [sum_filter] at h
    exact (Nat.mul_le_mul_left 64 h).trans
      (mul_sum_binary_light_small_permutation_radical_quotient_le_wide hm)
  change 64 * (∑ n ∈ s, r n) ≤ 7 * g (2 ^ m) at hother
  have hcap : 8 * (∑ n ∈ s, gWith (strictLargeOddPartClass n) n) ≤ g (2 ^ m) := by omega
  unfold LargeOddPartRemainderAfterPrimeCubesWithAt
  calc
    _ = 8 * (∑ n ∈ s, gWith (strictLargeOddPartClass n) n) := by
      congr 1
    _ ≤ _ := hcap

/-- The small permutation count supplies the reserved part of the strict allowance. -/
theorem strictLargeOddPartRemainderAfterSolvableAt_of_smallPermutation {m : ℕ}
    (hm : 256 ≤ m) (hother : StrictLargeOddPartAfterSmallPermutationAt m) :
    StrictLargeOddPartRemainderAfterSolvableAt m :=
  strictLargeOddPartRemainderAfterPrimeCubesWithAt_of_smallPermutation hm hother

/-- The strict comparison uses the smaller remainder and the effective 2-group bound. -/
theorem erdos_1160_sum_from_seven_of_smallPermutation_remainder {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 55) (hpower : PowerUpperBound 56 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hlarge : ∀ m, T ≤ m → StrictLargeOddPartAfterSmallPermutationAt m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_powerUpperBound_56 hT hT' hsmall hodd hearly hU hpower hmixed
    (fun m hm => strictLargeOddPartRemainderAfterSolvableAt_of_smallPermutation (hT.trans hm) (hlarge m hm))

end Erdos1160

/--
info: 'Erdos1160.erdos_1160_sum_from_seven_of_smallPermutation_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_smallPermutation_remainder
