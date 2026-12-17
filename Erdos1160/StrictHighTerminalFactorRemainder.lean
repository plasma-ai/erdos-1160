module

public import Erdos1160.RegularTerminalCoreFreeCoverage

import all Erdos1160.StrictHighSocleExcessRemainder
import all Erdos1160.StrictBinaryHeavyCatalogueRemainder
import all Erdos1160.StrictBinaryHeavyProductSocleRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The strict high remainder expressed by its actual terminal obstructions -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The remaining terminal exceeds its regular census allowance. An affordable normalizer
profile also requires a failed core cutoff and an exceptional actual simple factor. -/
def strictHighTerminalFactorClass (rank : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let b := highSocleExcessBits (n.factorization 2) m
  let U := highSocleCoreCutoff (n.factorization 2) m
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  ¬ highBinaryHeavyCatalogueClass n G ∧
    ¬ HasSolvableRadicalQuotientIn (HasCollectiveRankSocle rank) G ∧
    ¬ HasAffordableTerminalOrder b D ∧
    (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus b D →
      ¬ HasSmallTwoPartCoreQuotient U G ∧
        2 ^ ((m - (n.factorization 2 + 1)) / 3) < ordProj[2] (Nat.card D) ∧
        HasExceptionalBinarySocleFactor (U - (2 * (oddPart n).log2 + 1)) D)

theorem strictHighTerminalFactorClass_iff {rank : ℕ → ℕ} {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2) :
    strictHighTerminalFactorClass rank m n G ↔ ¬ highBinaryHeavyWideCoreClass rank m n G := by
  constructor
  · rintro ⟨hA, hB, hreg, hp⟩ (h | h | ⟨hcore, hcost⟩ | ⟨_, hcost⟩)
    · exact hA h
    · exact hB h
    · exact (hp hcost).1 hcore
    · exact hreg hcost
  · intro h
    obtain ⟨hreg, he⟩ := terminal_obstructions_of_wide_core_complement hG hnm hs h
    refine ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr (Or.inl hb)), hreg, fun hp => ?_⟩
    let a := n.factorization 2
    let t := m - (a + 1)
    have hn : 0 < n := hG ▸ Nat.card_pos
    have hstep : a + (oddPart n).log2 < m := by
      apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
      rw [pow_add]
      exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq
        (two_pow_mul_oddPart n)).trans_lt hnm
    have hst : (oddPart n).log2 ≤ t := Nat.le_sub_of_add_le (by omega)
    have hcore : ¬ HasSmallTwoPartCoreQuotient (highSocleCoreCutoff a m) G :=
      fun hc => h (Or.inr (Or.inr (Or.inl ⟨hc, hp⟩)))
    refine ⟨hcore, lt_of_not_ge (fun hd => ?_), he hp⟩
    obtain ⟨T, hT⟩ := hasSmallTwoPartCoreQuotient_of_terminal_binary_third hG hst hd
    exact hcore ⟨T, hT.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- Exactly the strict high orders and the original twenty-three parts in 1024. -/
def StrictHighBinaryHeavyTerminalFactorsAt (rank : ℕ → ℕ) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighTerminalFactorClass rank m n G) n) ≤
      23 * g (2 ^ m)

theorem strictHighBinaryHeavyAfterWideCoreAt_iff_terminalFactors {rank : ℕ → ℕ} {m : ℕ} :
    StrictHighBinaryHeavyAfterWideCoreAt rank m ↔ StrictHighBinaryHeavyTerminalFactorsAt rank m := by
  classical
  unfold StrictHighBinaryHeavyAfterWideCoreAt StrictHighBinaryHeavyAfterFamilyAt StrictHighBinaryHeavyTerminalFactorsAt
  suffices he : (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
      gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ ¬ highBinaryHeavyWideCoreClass rank m n G) n) =
      ∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
        gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighTerminalFactorClass rank m n G) n by
    rw [he]
  apply sum_congr rfl
  intro n hn
  simp only [strictHighBinaryHeavyProductSocleOrders, strictSmallPermutationOrders, mem_filter, mem_Ico] at hn
  have hnm := hn.1.1.2
  have hs := hn.2.1
  apply le_antisymm
  · exact Higman.gWith_le_of_order_cover fun G hG h => ⟨h.1, (strictHighTerminalFactorClass_iff hG hnm hs).mpr h.2⟩
  · exact Higman.gWith_le_of_order_cover fun G hG h => ⟨h.1, (strictHighTerminalFactorClass_iff hG hnm hs).mp h.2⟩

end Erdos1160

/-- info: 'Erdos1160.strictHighBinaryHeavyAfterWideCoreAt_iff_terminalFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictHighBinaryHeavyAfterWideCoreAt_iff_terminalFactors
