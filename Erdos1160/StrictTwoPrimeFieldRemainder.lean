module

public import Erdos1160.StrictTwoPrimeCatalogue
public import Erdos1160.StrictFiniteFieldProjectiveRemainder

import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy

/-!
# The strict remainder after the two-prime and projective catalogues
-/

public section

open Finset

namespace Erdos1160

open Classical in
private noncomputable def strictOrdersBeforeTwoPrime (m : ℕ) : Finset ℕ :=
  (strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
      (fun n => ¬ strictHighOddBinaryHeavy m n)

open Classical in
/-- Strict orders remaining after the joint two-prime catalogue charge. -/
noncomputable def strictOrdersAfterTwoPrimeCatalogue (m : ℕ) : Finset ℕ :=
  (strictOrdersBeforeTwoPrime m).filter fun n => ¬ FitsStrictTwoPrimeCatalogue m (oddPart n)

/-- The two-prime order count and the binary-light projective quotient count
leave twenty-one parts in 256 for the remaining classes. -/
def StrictLargeOddPartAfterTwoPrimeAndFieldProjectiveAt (m : ℕ) : Prop :=
  256 * (∑ n ∈ strictOrdersAfterTwoPrimeCatalogue m,
    gWith (strictFieldProjectiveRemainderClass m n) n) ≤ 21 * g (2 ^ m)

/-- Restore both catalogue charges to the original six-in-sixty-four remainder. -/
theorem strictLargeOddPartAfterBinaryHeavyAt_of_twoPrime_and_fieldProjective {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hother : StrictLargeOddPartAfterTwoPrimeAndFieldProjectiveAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavyAt m := by
  classical
  let s := strictOrdersBeforeTwoPrime m
  let P (n : ℕ) := FitsStrictTwoPrimeCatalogue m (oddPart n)
  let t := s.filter fun n => ¬ P n
  let f (n : ℕ) := gWith (strictSmallPermutationRemainderClass m n) n
  let R := strictFieldProjectiveRemainderClass m
  let L := HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation
  let flag (n : ℕ) := 7 * n.factorization 2 ≤ 5 * m
  have hmem {n : ℕ} (hn : n ∈ s) : n ∈ Ico 1 (2 ^ m) ∧ 17 ≤ oddPart n := by
    simp only [s, strictOrdersBeforeTwoPrime, strictSmallPermutationOrders, mem_filter] at hn
    exact ⟨hn.1.1, hn.1.2.1⟩
  have hsub : s.filter P ⊆ (Ico 1 (2 ^ m)).filter P := by
    intro n hn
    obtain ⟨hs, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(hmem hs).1, hp⟩
  have hclasses (n : ℕ) : f n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  have hprimeSum := (sum_le_sum (s := s.filter P) fun n _ => hclasses n).trans
    (sum_le_sum_of_subset hsub)
  have hprime := (Nat.mul_le_mul_left 128 hprimeSum).trans (mul_sum_strict_two_prime_catalogue_le hpower hm)
  have hrow (n : ℕ) : f n ≤ gWith (R n) n + (if flag n then gWith L n else 0) := by
    by_cases ha : flag n
    · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
      have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
        (P := strictSmallPermutationRemainderClass m n) (by
          intro G _ hG
          by_cases hL : L G
          · exact ⟨1, hL⟩
          · exact ⟨0, hG, fun h => hL h.2⟩)
      simpa [X, f, Fin.sum_univ_two, ha] using hh
    · simpa [f, ha] using Higman.gWith_le_of_order_cover (n := n)
        (P := strictSmallPermutationRemainderClass m n) (Q := R n) (fun _ _ hG => ⟨hG, fun h => ha h.1⟩)
  have hallsum := sum_le_sum (s := t) fun n _ => hrow n
  rw [sum_add_distrib] at hallsum
  have hlightSub : t.filter flag ⊆ (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n ∧ flag n) := by
    intro n hn
    obtain ⟨ht, hflag⟩ := mem_filter.mp hn
    have hs := hmem (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨hs.1, hs.2, hflag⟩
  have hl := sum_le_sum_of_subset hlightSub (f := gWith L)
  rw [sum_filter] at hl
  have hlight := (Nat.mul_le_mul_left 256 hl).trans (mul_sum_binary_light_small_residue_or_field_projective_le hm)
  change 256 * (∑ n ∈ t, if flag n then gWith L n else 0) ≤ g (2 ^ m) at hlight
  change 256 * (∑ n ∈ t, gWith (R n) n) ≤ 21 * g (2 ^ m) at hother
  have hsplit : (∑ n ∈ s.filter P, f n) + (∑ n ∈ t, f n) = ∑ n ∈ s, f n :=
    sum_filter_add_sum_filter_not s P f
  change 64 * (∑ n ∈ s, f n) ≤ 6 * g (2 ^ m)
  omega

end Erdos1160

/-- info: 'Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_twoPrime_and_fieldProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterBinaryHeavyAt_of_twoPrime_and_fieldProjective
