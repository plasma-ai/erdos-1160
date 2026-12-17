module

public import Erdos1160.StrictHighTerminalPermutationRemainder
public import Erdos1160.StrictHighFrobeniusFactors
public import Erdos1160.ProjectiveDiagonalTerminals
public import Erdos1160.HigherProjectiveOuterTerminals
import all Erdos1160.StrictBinaryHeavyCatalogueRemainder
import all Erdos1160.StrictHighSocleExcessRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import all Erdos1160.StrictBinaryHeavyProductSocleRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The high remainder after counting diagonal and two-generator outer extensions -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Actual terminals between PSL and PGL, and rank-two outer extensions with a bounded binary core. -/
def highProjectiveDiagonalOrOuterClass (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType G ∨
    HasSmallCoreWithRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient n G

def highBinaryHeavyAfterDiagonalClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavyTerminalPermutationClass a m n G ∨ highProjectiveDiagonalOrOuterClass n G

theorem mul_sum_high_after_diagonal_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavyAfterDiagonalClass a m n) n) ≤ g (2 ^ m) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let C (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith
    rankSylowNormalizerSimpleCensus (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let R (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasAffordableTerminalOrder
    (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let P := HasAffordableTerminalPermutation m
  let J := HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType
  let O := HasSmallCoreWithRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient
  let D (n : ℕ) (G : FiniteGrp.{0}) := R n G ∨ P n G ∨ J G ∨ O n G
  have hb : 32768 * 16 ≤ 2 ^ m := (show 2 ^ 19 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hR : 32768 * (∑ n ∈ s, gWith (R n) n) ≤ g (2 ^ m) :=
    mul_sum_wide_core_socle_regular_orders_le hpower (high_row_power_cutoff m) hb
  have hP : 32768 * (∑ n ∈ s, gWith (P n) n) ≤ g (2 ^ m) :=
    mul_sum_high_terminal_permutation_le hpower (high_row_power_cutoff m) hb
  have hJ : 32768 * (∑ n ∈ s, gWith J n) ≤ g (2 ^ m) :=
    mul_sum_high_higherProjectiveDiagonal_radical_quotients_le hpower (high_row_power_cutoff m) hb
  have hO : 32768 * (∑ n ∈ s, gWith (O n) n) ≤ g (2 ^ m) :=
    mul_sum_high_higherProjectiveSocleWithRankTwoQuotient_le hpower (high_row_power_cutoff m) hb
  have hD : 8192 * (∑ n ∈ s, gWith (D n) n) ≤ g (2 ^ m) := by
    have hh (n : ℕ) : gWith (D n) n ≤ gWith (R n) n + gWith (P n) n + gWith J n + gWith (O n) n := by
      let X : Fin 4 → FiniteGrp.{0} → Prop := ![R n, P n, J, O n]
      have h := Higman.gWith_le_sum_of_order_cover X (n := n) (P := D n) (by
        rintro _ _ (hr | hp | hj | ho)
        · exact ⟨0, hr⟩
        · exact ⟨1, hp⟩
        · exact ⟨2, hj⟩
        · exact ⟨3, ho⟩)
      rw [Fin.sum_univ_four] at h
      exact h
    have he := sum_le_sum (s := s) fun n _ => hh n
    simp only [sum_add_distrib] at he
    omega
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (mul_sum_high_socle_union_le a hm hpower C D
    (mul_sum_wide_core_socle_normalizer_profiles_le hpower (high_row_power_cutoff m) (high_row_budget hm)) hD)
  intro n _
  apply Higman.gWith_le_of_order_cover
  rintro G _ (((h | h | h | h) | h) | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- An actual terminal in the remaining count has a noncatalogue Frobenius factor
and fails both projective extension tests. -/
def StrictHighAfterDiagonalAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighAfterTerminalPermutationClass a m n G ∧
      HasNoncatalogueFrobeniusSocleFactor (FiniteGrp.of (G ⧸ solvableRadical G)) ∧
      ¬ highProjectiveDiagonalOrOuterClass n G) n) ≤ 23 * g (2 ^ m)

theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_diagonal {a : ℕ → ℕ} {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16) (h : StrictHighAfterDiagonalAt a m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m := by
  apply strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders _ hm hpower
    (mul_sum_high_after_diagonal_le a hm hpower) _ hother
  classical
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) h
  intro n hn
  simp only [strictHighBinaryHeavyProductSocleOrders, strictSmallPermutationOrders, mem_filter, mem_Ico] at hn
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨hb, hc⟩
  have hp := (strictHighAfterTerminalPermutationClass_iff hG hn.1.1.2 hn.2.1).mpr (fun hp => hc (Or.inl hp))
  exact ⟨hb, hp, hasNoncatalogueFrobeniusSocleFactor_of_strictHighTerminalFactorClass hp.1, fun hj => hc (Or.inr hj)⟩

end Erdos1160

/-- info: 'Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_diagonal
