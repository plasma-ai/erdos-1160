module

public import Erdos1160.HighCoreSocleFactorObstruction
public import Erdos1160.TallRegularTerminalSize

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.StrictHighSocleExcessRemainder

/-! # Affordable regular terminal quotients on tall binary rows -/

@[expose] public section

open Finset

namespace Erdos1160

/-- On a tall row every affordable regular terminal forces the required core cutoff,
with no conditions on the structure of the terminal or its solvable preimage. -/
theorem hasSmallTwoPartCoreQuotient_of_tall_affordable_regular {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (htall : 16 * (m - (n.factorization 2 + 1)) ≤ n.factorization 2)
    (hD : HasSolvableRadicalQuotientIn (HasAffordableTerminalOrder
      (highSocleExcessBits (n.factorization 2) m)) G) :
    HasSmallTwoPartCoreQuotient (highSocleCoreCutoff (n.factorization 2) m) G := by
  let a := n.factorization 2
  let s := (oddPart n).log2
  let t := m - (a + 1)
  let U := highSocleCoreCutoff a m
  let b := highSocleExcessBits a m
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  let d := Nat.card D
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hstep : a + s < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq
      (two_pow_mul_oddPart n)).trans_lt hnm
  have hst : s ≤ t := Nat.le_sub_of_add_le (by omega)
  have hU : 2 * s + 1 ≤ U := small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos
    ((two_pow_mul_oddPart n).trans_lt hnm)
  have hbudget : max (2 ^ 80) b ≤ 2 ^ (U - (2 * s + 1)) :=
    terminal_bits_le_two_pow_core_headroom hst (hs.trans hst) htall
  have hsize : d ≤ max (2 ^ 80) b := by
    by_cases hlog : 80 ≤ d.log2
    · exact (card_le_bits_of_affordable_regular_terminal D hD hlog).trans (le_max_right _ _)
    · exact (Nat.lt_log2_self.le.trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show d.log2 + 1 ≤ 80 by omega))).trans (le_max_left _ _)
  apply hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance hG
    (b := U - (2 * s + 1)) (Nat.add_sub_of_le hU).le
  have hord : ordProj[2] d ≤ 2 ^ (U - (2 * s + 1)) := (Nat.ordProj_le 2 Nat.card_pos.ne').trans (hsize.trans hbudget)
  exact hord.trans (Nat.le_mul_of_pos_right _ (pow_pos (odd_oddPart Nat.card_pos.ne').pos 2))

/-- All solvable radicals above the full affordable regular census share the same weighted
estimate on tall high rows. No binary-core restriction appears in the counted class. -/
theorem mul_sum_tall_affordable_regular_terminals_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with (165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2) ∧
      16 * (m - (n.factorization 2 + 1)) ≤ n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn (HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m))) n) ≤
        g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let T := (Ico 1 (2 ^ m)).filter fun n => (165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2) ∧
    16 * (m - (n.factorization 2 + 1)) ≤ n.factorization 2
  let P (n : ℕ) := HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m)
  let Q (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (P n) (highSocleCoreCutoff (n.factorization 2) m)
  have hsub : T ⊆ S := fun _ hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  refine le_trans (Nat.mul_le_mul_left L ?_) (mul_sum_wide_core_socle_regular_orders_le hpower hM hbudget)
  change (∑ n ∈ T, gWith (HasSolvableRadicalQuotientIn (P n)) n) ≤ ∑ n ∈ S, gWith (Q n) n
  refine (sum_le_sum (g := fun n => gWith (Q n) n) ?_).trans (sum_le_sum_of_subset hsub)
  intro n hn
  obtain ⟨hi, ⟨hs, _⟩, htall⟩ := mem_filter.mp hn
  apply Higman.gWith_le_of_order_cover
  intro G hG h
  exact ⟨hasSmallTwoPartCoreQuotient_of_tall_affordable_regular hG (mem_Ico.mp hi).2 hs htall h, h⟩

/-- An uncounted group with an affordable terminal has an exceptional simple factor.
On a tall row the full regular terminal census also exceeds the allowance. -/
theorem tall_regular_or_exceptional_of_wide_core_complement {rank : ℕ → ℕ} {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (h : ¬ highBinaryHeavyWideCoreClass rank m n G) :
    let b := highSocleExcessBits (n.factorization 2) m
    let U := highSocleCoreCutoff (n.factorization 2) m
    let D := FiniteGrp.of (G ⧸ solvableRadical G)
    ((¬ HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus b D ∧ ¬ HasAffordableTerminalOrder b D) ∨
      HasExceptionalBinarySocleFactor (U - (2 * (oddPart n).log2 + 1)) D) ∧
    (16 * (m - (n.factorization 2 + 1)) ≤ n.factorization 2 → ¬ HasAffordableTerminalOrder b D) := by
  let b := highSocleExcessBits (n.factorization 2) m
  let U := highSocleCoreCutoff (n.factorization 2) m
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hU : 2 * (oddPart n).log2 + 1 ≤ U := small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos
    ((two_pow_mul_oddPart n).trans_lt hnm)
  constructor
  · by_cases hcore : HasSmallTwoPartCoreQuotient U G
    · exact Or.inl ⟨fun hp => h (Or.inr (Or.inr (Or.inl ⟨hcore, hp⟩))),
        fun hp => h (Or.inr (Or.inr (Or.inr ⟨hcore, hp⟩)))⟩
    · exact Or.inr (exceptionalBinarySocleFactor_of_core_cutoff_failure hG hU hcore)
  · intro htall hD
    exact h (Or.inr (Or.inr (Or.inr
      ⟨hasSmallTwoPartCoreQuotient_of_tall_affordable_regular hG hnm hs htall hD, hD⟩)))

end Erdos1160

/-- info: 'Erdos1160.mul_sum_tall_affordable_regular_terminals_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_tall_affordable_regular_terminals_le
