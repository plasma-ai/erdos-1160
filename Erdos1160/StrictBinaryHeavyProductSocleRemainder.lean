module

public import Erdos1160.BinaryHeavyProductSocle
public import Erdos1160.ProjectiveProductSocleRemainder

import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy

/-!
# The high odd binary-heavy remainder outside the mixed socle family
-/

public section

open Finset

namespace Erdos1160

open Classical in
/-- The high binary-heavy rows of the strict comparison after the small
permutation, twenty-one, twenty-seven and fourth-power order filters. -/
noncomputable def strictHighBinaryHeavyProductSocleOrders (m : ℕ) : Finset ℕ :=
  (strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
      (strictHighOddBinaryHeavy m)

/-- On a high binary-heavy row, the strict complement counts only the
previous strict class with radical quotient outside the mixed socle family. -/
def StrictHighBinaryHeavyAfterProductSocleAt (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧
      ¬ HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle G) n) ≤ 23 * g (2 ^ m)

/-- The strict high complement and the separate nineteen-in-256 remainder
restore the strict estimate after the small permutation and twenty-one counts. -/
theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_mixed_socle_remainders {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hhigh : StrictHighBinaryHeavyAfterProductSocleAt m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m := by
  classical
  let s := strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m
  let high := strictHighOddBinaryHeavy m
  let P := strictSmallPermutationRemainderClass m
  let L := HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle
  let R (n : ℕ) (G : FiniteGrp.{0}) := P n G ∧ ¬ L G
  have hrow (n : ℕ) : gWith (P n) n ≤ gWith (R n) n + gWith L n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n) (P := P n) (by
      intro G _ hG
      by_cases hL : L G
      · exact ⟨1, hL⟩
      · exact ⟨0, hG, hL⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsub : s.filter high ⊆ (Ico 1 (2 ^ m)).filter high := by
    intro n hn
    obtain ⟨hs, hh⟩ := mem_filter.mp hn
    simp only [s, strictSmallPermutationOrders, mem_filter] at hs
    exact mem_filter.mpr ⟨hs.1, hh⟩
  have hbudget : 1024 * 16 ≤ 2 ^ m := by
    change 2 ^ 14 ≤ 2 ^ m
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : 1024 * (∑ n ∈ s.filter high, gWith L n) ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 1024 (sum_le_sum_of_subset hsub)).trans
      (mul_sum_binary_heavy_mixed_socle_radical_quotient_le hpower
        ((by decide : 56 ≤ 417).trans (le_max_left _ _)) hbudget)
  change 1024 * (∑ n ∈ s.filter high, gWith (R n) n) ≤ 23 * g (2 ^ m) at hhigh
  have hhighRows := sum_le_sum (s := s.filter high) fun n _ => hrow n
  rw [sum_add_distrib] at hhighRows
  have hhighTotal : 1024 * (∑ n ∈ s.filter high, gWith (P n) n) ≤ 24 * g (2 ^ m) := by
    calc
      _ ≤ 1024 * ((∑ n ∈ s.filter high, gWith (R n) n) +
          (∑ n ∈ s.filter high, gWith L n)) := Nat.mul_le_mul_left 1024 hhighRows
      _ ≤ _ := by
        rw [Nat.mul_add]
        exact (Nat.add_le_add hhigh hL).trans_eq (by omega)
  let low := s.filter (fun n => ¬ high n)
  let p (n : ℕ) := oddPart n = 33
  have hrest := strictLargeOddPartAfterThirtyThree_of_projective_or_product_socle hm hother
  change 64 * (∑ n ∈ low.filter (fun n => ¬ p n), gWith (P n) n) ≤ 5 * g (2 ^ m) at hrest
  have h33sub : low.filter p ⊆ (Ico 1 (2 ^ m)).filter (fun n => oddPart n = 33 ∨ oddPart n = 35) := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    simp only [low, s, strictSmallPermutationOrders, mem_filter] at hn
    exact mem_filter.mpr ⟨hn.1.1, Or.inl hp⟩
  have hclasses (n : ℕ) : gWith (P n) n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  have h33sum : (∑ n ∈ low.filter p, gWith (P n) n) ≤
      ∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => oddPart n = 33 ∨ oddPart n = 35), g n :=
    (sum_le_sum fun n _ => hclasses n).trans (sum_le_sum_of_subset h33sub)
  have h33 := (Nat.mul_le_mul_left 128 h33sum).trans
    (mul_sum_odd_thirty_three_or_thirty_five_le_from_256 hpower hm)
  have hsplit33 := sum_filter_add_sum_filter_not low p (fun n => gWith (P n) n)
  have hlowTotal : 128 * (∑ n ∈ low, gWith (P n) n) ≤ 11 * g (2 ^ m) := by
    have hrest' : 128 * (∑ n ∈ low.filter (fun n => ¬ p n), gWith (P n) n) ≤ 10 * g (2 ^ m) := by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 2 hrest
    rw [← hsplit33, Nat.mul_add]
    exact (Nat.add_le_add h33 hrest').trans_eq (by omega)
  have hsplit : (∑ n ∈ s.filter high, gWith (P n) n) + (∑ n ∈ low, gWith (P n) n) =
      ∑ n ∈ s, gWith (P n) n := sum_filter_add_sum_filter_not s high _
  have hhi : 128 * (∑ n ∈ s.filter high, gWith (P n) n) ≤ 3 * g (2 ^ m) := by omega
  have htotal : 128 * (∑ n ∈ s, gWith (P n) n) ≤ 14 * g (2 ^ m) := by
    rw [← hsplit, Nat.mul_add]
    exact (Nat.add_le_add hhi hlowTotal).trans_eq (by omega)
  change 64 * (∑ n ∈ s, gWith (P n) n) ≤ 7 * g (2 ^ m)
  omega

end Erdos1160

/-- info: 'Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_mixed_socle_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_mixed_socle_remainders
