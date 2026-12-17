module

public import Erdos1160.FiniteFieldProjectiveRemainder
public import Erdos1160.ProjectiveProductSocleQuotients
public import Erdos1160.StrictFiniteFieldProjectiveRemainder

import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import Mathlib.Tactic.Tauto

/-!
# Strict and eventual large odd-part remainders after the mixed simple socle count
-/

public section

open Filter Finset

namespace Erdos1160

def strictProjectiveOrProductSocleRemainderClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  strictBeforeFieldProjectiveClass m n G ∧ ¬ (7 * n.factorization 2 ≤ 5 * m ∧
    HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle G)

/-- The old strict remainder loses exactly its binary-light classes with the indicated radical quotient socle. -/
theorem strictProjectiveOrProductSocleRemainderClass_iff (m n : ℕ) (G : FiniteGrp.{0}) :
    strictProjectiveOrProductSocleRemainderClass m n G ↔ strictFieldProjectiveRemainderClass m n G ∧
      ¬ (7 * n.factorization 2 ≤ 5 * m ∧ HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle G) := by
  unfold strictProjectiveOrProductSocleRemainderClass strictFieldProjectiveRemainderClass
    strictBeforeFieldProjectiveClass HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle
  tauto

/-- The enlarged family uses the same one-in-256 allowance as the representation catalogue. -/
def StrictLargeOddPartAfterProjectiveOrProductSocleAt (m : ℕ) : Prop :=
  256 * (∑ n ∈ strictFieldProjectiveOrders m, gWith (strictProjectiveOrProductSocleRemainderClass m n) n) ≤
    19 * g (2 ^ m)

theorem strictLargeOddPartAfterThirtyThree_of_projective_or_product_socle {m : ℕ} (hm : 256 ≤ m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) : StrictLargeOddPartAfterThirtyThreeAndBinaryHeavyAt m := by
  classical
  let s := strictFieldProjectiveOrders m
  let L := HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle
  let R := strictProjectiveOrProductSocleRemainderClass m
  let flag (n : ℕ) := 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (strictSmallPermutationRemainderClass m n) n ≤
      gWith (R n) n + (if flag n then gWith L n else 0) := by
    by_cases ha : flag n
    · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
      have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
        (P := strictSmallPermutationRemainderClass m n) (by
          intro G _ hG
          by_cases hL : L G
          · exact ⟨1, hL⟩
          · exact ⟨0, hG, fun h => hL h.2⟩)
      simpa [X, Fin.sum_univ_two, ha] using hh
    · simpa [ha] using Higman.gWith_le_of_order_cover (n := n)
        (P := strictSmallPermutationRemainderClass m n) (Q := R n) (fun _ _ hG => ⟨hG, fun h => ha h.1⟩)
  have hallsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hallsum
  have hsub : s.filter flag ⊆ ((Ico 1 (2^m)).filter (fun n => 17 ≤ oddPart n ∧ flag n)) := by
    intro n hn
    obtain ⟨hs, hflag⟩ := mem_filter.mp hn
    simp only [s, strictFieldProjectiveOrders, strictSmallPermutationOrders, mem_filter] at hs
    exact mem_filter.mpr ⟨hs.1.1.1, hs.1.1.2.1, hflag⟩
  have hl := sum_le_sum_of_subset hsub (f := gWith L)
  rw [sum_filter] at hl
  have hlight := (Nat.mul_le_mul_left 256 hl).trans (mul_sum_binary_light_projective_representation_or_product_socle_le hm)
  change 256 * (∑ n ∈ s, if flag n then gWith L n else 0) ≤ g (2^m) at hlight
  change 256 * (∑ n ∈ s, gWith (R n) n) ≤ 19*g (2^m) at hother
  change 64 * (∑ n ∈ s, gWith (strictSmallPermutationRemainderClass m n) n) ≤ 5*g (2^m)
  omega

/-- The normalizer profile and the enlarged projective and product-socle class on binary-light rows. -/
def HasNormalizerProfileOrProjectiveOrProductSocleQuotient (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m)) G ∨
    HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle G

theorem mul_sum_binary_light_normalizer_or_projective_or_product_socle_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) n) ≤ 2*g (2^m) := by
  classical
  let A := HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m))
  let B := HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) n ≤
      gWith A n + gWith B n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![A, B]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
      (P := HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) (by
        rintro G _ (ha | hb)
        · exact ⟨0, ha⟩
        · exact ⟨1, hb⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hsum
  have ha : 256 * (∑ n ∈ s, gWith A n) ≤ g (2^m) := mul_sum_binary_light_sylow_normalizer_profiles_le hm
  have hb : 256 * (∑ n ∈ s, gWith B n) ≤ g (2^m) := mul_sum_binary_light_projective_representation_or_product_socle_le hm
  change 256 * (∑ n ∈ s, gWith (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) n) ≤ 2*g (2^m)
  omega

/-- The remaining 29/256 estimate excludes both counted radical quotient classes
on the binary-light rows. -/
theorem exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) Q m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_light hpower Q _
    ((eventually_ge_atTop 256).mono fun _ hm => mul_sum_binary_light_normalizer_or_projective_or_product_socle_le hm)
    hother

/-- The eventual remainder makes the same additional exclusion while retaining the bounded-order and normalizer counts. -/
theorem remainingAfterBoundedAndLight_projective_or_product_socle_iff (Q m n : ℕ) (G : FiniteGrp.{0}) :
    remainingAfterBoundedAndLight (HasNormalizerProfileOrProjectiveOrProductSocleQuotient m) Q m n G ↔
      remainingAfterBoundedAndLight (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m n G ∧
        ¬ (7 * n.factorization 2 ≤ 5 * m ∧ HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle G) := by
  unfold remainingAfterBoundedAndLight HasNormalizerProfileOrProjectiveOrProductSocleQuotient
    HasNormalizerProfileOrResidueOrFieldProjectiveQuotient HasSolvableRadicalQuotientIn
    HasProjectiveRepresentationOrProductSocle
  tauto

end Erdos1160

/-- info: 'Erdos1160.exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_largeOddPartRemainderBound_of_remaining_normalizer_projective_and_product_socle
