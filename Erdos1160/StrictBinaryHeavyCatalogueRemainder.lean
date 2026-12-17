module

public import Erdos1160.BinaryHeavyMatrixCatalogue
public import Erdos1160.StrictBinaryHeavyProductSocleRemainder
import all Erdos1160.StrictBinaryHeavyProductSocleRemainder

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy

/-!
# Matrix and permutation radical quotients on the strict high binary-heavy rows
-/

public section

open Finset

namespace Erdos1160

/-- The mixed socle family and the three small-core families on a high row. -/
def highBinaryHeavyCatalogueClass (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle G ∨
    HasSmallCoreWithRadicalQuotientIn HasSmallFieldProjectiveRepresentation n G ∨
    HasSmallCoreWithRadicalQuotientIn HasSmallProjectiveRepresentation n G ∨
    HasSmallCoreWithRadicalQuotientIn HasSmallFaithfulPermutationAction n G

/-- Each of the four catalogue families can use one quarter of the chosen allowance. -/
theorem mul_sum_high_binary_heavy_catalogue_le_of_budget {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : (4 * L) * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavyCatalogueClass n) n) ≤ g (2 ^ m) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter (strictHighOddBinaryHeavy m)
  let A := HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle
  let B := HasSmallCoreWithRadicalQuotientIn HasSmallFieldProjectiveRepresentation
  let residue := HasSmallCoreWithRadicalQuotientIn HasSmallProjectiveRepresentation
  let D := HasSmallCoreWithRadicalQuotientIn HasSmallFaithfulPermutationAction
  have hrow (n : ℕ) : gWith (highBinaryHeavyCatalogueClass n) n ≤
      gWith A n + gWith (B n) n + gWith (residue n) n + gWith (D n) n := by
    let X : Fin 4 → FiniteGrp.{0} → Prop := ![A, B n, residue n, D n]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n) (P := highBinaryHeavyCatalogueClass n) (by
      rintro _ _ (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩)
    rw [Fin.sum_univ_four] at hh
    exact hh
  have hA : (4 * L) * (∑ n ∈ s, gWith A n) ≤ g (2 ^ m) :=
    mul_sum_binary_heavy_mixed_socle_radical_quotient_le hpower hM hbudget
  have hB : (4 * L) * (∑ n ∈ s, gWith (B n) n) ≤ g (2 ^ m) :=
    mul_sum_binary_heavy_small_core_radical_quotient_in_le _ hasSmallFieldProjectiveRepresentation_mulEquiv_iff
      gWith_radical_free_small_field_projective_le_chiefFactorEnvelope hpower hM hbudget
  have hC : (4 * L) * (∑ n ∈ s, gWith (residue n) n) ≤ g (2 ^ m) :=
    mul_sum_binary_heavy_small_core_radical_quotient_in_le _ hasSmallProjectiveRepresentation_mulEquiv_iff
      gWith_radical_free_small_residue_projective_le_chiefFactorEnvelope hpower hM hbudget
  have hD : (4 * L) * (∑ n ∈ s, gWith (D n) n) ≤ g (2 ^ m) :=
    mul_sum_binary_heavy_small_core_radical_quotient_in_le _ hasSmallFaithfulPermutationAction_mulEquiv_iff
      (fun d hd => (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans
        (gWith_small_faithful_permutation_action_le_chiefFactorEnvelope d hd)) hpower hM hbudget
  have hs := sum_le_sum (s := s) fun n _ => hrow n
  simp only [sum_add_distrib] at hs
  have hs' := Nat.mul_le_mul_left (4 * L) hs
  simp only [Nat.mul_add] at hs'
  change L * (∑ n ∈ s, gWith (highBinaryHeavyCatalogueClass n) n) ≤ g (2 ^ m)
  apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hs'.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC) hD).trans_eq (by omega))

/-- The four families together use the original one part in 1024. -/
theorem mul_sum_high_binary_heavy_catalogue_le {m : ℕ} (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavyCatalogueClass n) n) ≤ g (2 ^ m) :=
  mul_sum_high_binary_heavy_catalogue_le_of_budget hpower
    ((by decide : 56 ≤ 417).trans (le_max_left _ _))
    (show 2 ^ 16 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))

/-- The strict high rows outside a counted family retain twenty-three parts in 1024. -/
def StrictHighBinaryHeavyAfterFamilyAt (F : ℕ → FiniteGrp.{0} → Prop) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ ¬ F n G) n) ≤ 23 * g (2 ^ m)

@[expose] def StrictHighBinaryHeavyAfterCatalogueAt (m : ℕ) : Prop :=
  StrictHighBinaryHeavyAfterFamilyAt highBinaryHeavyCatalogueClass m

/-- The strict high complement and the separate nineteen-in-256 remainder
restore the strict estimate after the small permutation and twenty-one counts. -/
theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders
    (F : ℕ → FiniteGrp.{0} → Prop) {m : ℕ} (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hfamily : 1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (F n) n) ≤ g (2 ^ m))
    (hhigh : StrictHighBinaryHeavyAfterFamilyAt F m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m := by
  classical
  let s := strictSmallPermutationOrders
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m
  let high := strictHighOddBinaryHeavy m
  let P := strictSmallPermutationRemainderClass m
  let L := F
  let R (n : ℕ) (G : FiniteGrp.{0}) := P n G ∧ ¬ L n G
  have hrow (n : ℕ) : gWith (P n) n ≤ gWith (R n) n + gWith (L n) n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L n]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n) (P := P n) (by
      intro G _ hG
      by_cases hL : L n G
      · exact ⟨1, hL⟩
      · exact ⟨0, hG, hL⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsub : s.filter high ⊆ (Ico 1 (2 ^ m)).filter high := by
    intro n hn
    obtain ⟨hs, hh⟩ := mem_filter.mp hn
    simp only [s, strictSmallPermutationOrders, mem_filter] at hs
    exact mem_filter.mpr ⟨hs.1, hh⟩
  have hL : 1024 * (∑ n ∈ s.filter high, gWith (L n) n) ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 1024 (sum_le_sum_of_subset hsub)).trans
      hfamily
  change 1024 * (∑ n ∈ s.filter high, gWith (R n) n) ≤ 23 * g (2 ^ m) at hhigh
  have hhighRows := sum_le_sum (s := s.filter high) fun n _ => hrow n
  rw [sum_add_distrib] at hhighRows
  have hhighTotal : 1024 * (∑ n ∈ s.filter high, gWith (P n) n) ≤ 24 * g (2 ^ m) := by
    calc
      _ ≤ 1024 * ((∑ n ∈ s.filter high, gWith (R n) n) +
          (∑ n ∈ s.filter high, gWith (L n) n)) := Nat.mul_le_mul_left 1024 hhighRows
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

/-- The catalogue estimate and its high-row complement give the strict remainder. -/
theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_catalogue_remainders {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (hhigh : StrictHighBinaryHeavyAfterCatalogueAt m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m :=
  strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders
    highBinaryHeavyCatalogueClass hm hpower (mul_sum_high_binary_heavy_catalogue_le hm hpower) hhigh hother

end Erdos1160
