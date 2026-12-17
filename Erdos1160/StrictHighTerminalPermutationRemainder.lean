module

public import Erdos1160.StrictHighTerminalFactorRemainder
public import Erdos1160.TerminalSolvableIntersectionActions
import all Erdos1160.StrictHighSocleExcessRemainder
import all Erdos1160.StrictBinaryHeavyCatalogueRemainder
import all Erdos1160.StrictBinaryHeavyProductSocleRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The strict high remainder after counting affordable terminal actions -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The seven high families together with all affordable permutation terminals. -/
def highBinaryHeavyTerminalPermutationClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavyWideCoreClass a m n G ∨ HasAffordableTerminalPermutation m n G

theorem mul_sum_high_binary_heavy_terminal_permutation_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavyTerminalPermutationClass a m n) n) ≤ g (2 ^ m) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let C (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith
    rankSylowNormalizerSimpleCensus (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let R (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasAffordableTerminalOrder
    (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let P := HasAffordableTerminalPermutation m
  let D (n : ℕ) (G : FiniteGrp.{0}) := R n G ∨ P n G
  have hbudget : 16384 * 16 ≤ 2 ^ m := (show 2 ^ 18 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hR : 16384 * (∑ n ∈ s, gWith (R n) n) ≤ g (2 ^ m) :=
    mul_sum_wide_core_socle_regular_orders_le hpower (high_row_power_cutoff m) hbudget
  have hP : 16384 * (∑ n ∈ s, gWith (P n) n) ≤ g (2 ^ m) :=
    mul_sum_high_terminal_permutation_le hpower (high_row_power_cutoff m) hbudget
  have hD : 8192 * (∑ n ∈ s, gWith (D n) n) ≤ g (2 ^ m) := by
    have hh (n : ℕ) : gWith (D n) n ≤ gWith (R n) n + gWith (P n) n := by
      let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, P n]
      have h := Higman.gWith_le_sum_of_order_cover X (n := n) (P := D n) (by
        rintro _ _ (hr | hp)
        · exact ⟨0, hr⟩
        · exact ⟨1, hp⟩)
      simpa [X, Fin.sum_univ_two] using h
    have hh' := sum_le_sum (s := s) fun n _ => hh n
    rw [sum_add_distrib] at hh'
    omega
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (mul_sum_high_socle_union_le a hm hpower C D
    (mul_sum_wide_core_socle_normalizer_profiles_le hpower (high_row_power_cutoff m) (high_row_budget hm)) hD)
  intro n _
  apply Higman.gWith_le_of_order_cover
  rintro G _ ((h | h | h | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- An uncounted terminal has neither an affordable action nor a solvable subgroup of
index at most one third of the available height. -/
def strictHighAfterTerminalPermutationClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let k := (m - (n.factorization 2 + 1)) / 3
  let D := G ⧸ solvableRadical G
  strictHighTerminalFactorClass a m n G ∧ ¬ HasAffordableTerminalPermutation m n G ∧
    ¬ HasTerminalPermutationDegree k (FiniteGrp.of D) ∧ k < Nat.card (Sylow 2 D) ∧
    (∀ H : Subgroup D, Group.IsSolvable H → k < H.index) ∧
    (∀ r (H : Fin r → Subgroup D), Group.IsSolvable (⨅ i, H i : Subgroup D) → k < ∑ i, (H i).index) ∧
    (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus (highSocleExcessBits (n.factorization 2) m)
      (FiniteGrp.of D) →
      ¬ TerminalBinaryMassFits n (highSocleCoreCutoff (n.factorization 2) m) (Nat.card D) ∧
        2 ^ (m - (n.factorization 2 + 1)) * oddPart (Nat.card D) ^ 5 < (ordProj[2] (Nat.card D)) ^ 3)

theorem strictHighAfterTerminalPermutationClass_iff {a : ℕ → ℕ} {m n : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2) :
    strictHighAfterTerminalPermutationClass a m n G ↔ ¬ highBinaryHeavyTerminalPermutationClass a m n G := by
  constructor
  · rintro ⟨hf, hp, _, _, _⟩ (h | h)
    · exact (strictHighTerminalFactorClass_iff hG hnm hs).mp hf h
    · exact hp h
  · intro h
    have hp : ¬ HasAffordableTerminalPermutation m n G := fun hP => h (Or.inr hP)
    have hdeg : ¬ HasTerminalPermutationDegree ((m - (n.factorization 2 + 1)) / 3)
        (FiniteGrp.of (G ⧸ solvableRadical G)) := fun hd => hp (hasAffordableTerminalPermutation_of_third_degree hd)
    have hF := (strictHighTerminalFactorClass_iff hG hnm hs).mpr (fun hF => h (Or.inl hF))
    refine ⟨hF, hp, hdeg, ?_, ?_, ?_, ?_⟩
    · exact lt_of_not_ge (fun hk => hdeg (hasTerminalPermutationDegree_mono hk (terminalPermutationDegree_sylow_two_count G)))
    · intro H hH
      let : Group.IsSolvable H := hH
      exact lt_of_not_ge (fun hk => hp (hasAffordableTerminalPermutation_of_solvable_index H hk))
    · intro r H hH
      let : Group.IsSolvable (⨅ i, H i : Subgroup _) := hH
      exact lt_of_not_ge (fun hk => hp (hasAffordableTerminalPermutation_of_solvable_intersection H hk))
    · intro hprof
      have hcore := (hF.2.2.2 hprof).1
      have hfit := fun hw => hcore (hasSmallTwoPartCoreQuotient_of_terminalBinaryMassFits hG hw)
      have hn : 0 < n := hG ▸ Nat.card_pos
      have hstep : n.factorization 2 + (oddPart n).log2 < m := by
        apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
        rw [pow_add]
        exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq
          (two_pow_mul_oddPart n)).trans_lt hnm
      have hst : (oddPart n).log2 ≤ m - (n.factorization 2 + 1) := by omega
      exact ⟨hfit, lt_of_not_ge fun hw => hfit (terminalBinaryMassFits_of_relative_third hst hw Nat.card_pos)⟩

/-- The exact high-row count outside the permutation terminals uses the same twenty-three parts. -/
def StrictHighAfterTerminalPermutationAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighAfterTerminalPermutationClass a m n G) n) ≤
      23 * g (2 ^ m)

theorem strictHighBinaryHeavyAfterFamilyAt_of_terminalPermutation {a : ℕ → ℕ} {m : ℕ}
    (h : StrictHighAfterTerminalPermutationAt a m) :
    StrictHighBinaryHeavyAfterFamilyAt (highBinaryHeavyTerminalPermutationClass a m) m := by
  classical
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) h
  intro n hn
  simp only [strictHighBinaryHeavyProductSocleOrders, strictSmallPermutationOrders, mem_filter, mem_Ico] at hn
  exact Higman.gWith_le_of_order_cover fun G hG h =>
    ⟨h.1, (strictHighAfterTerminalPermutationClass_iff hG hn.1.1.2 hn.2.1).mpr h.2⟩

theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_terminalPermutation {a : ℕ → ℕ} {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16)
    (h : StrictHighAfterTerminalPermutationAt a m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m :=
  strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders _ hm hpower
    (mul_sum_high_binary_heavy_terminal_permutation_le a hm hpower)
    (strictHighBinaryHeavyAfterFamilyAt_of_terminalPermutation h) hother

end Erdos1160

/-- info: 'Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_terminalPermutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_terminalPermutation
