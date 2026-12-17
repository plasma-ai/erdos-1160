module

public import Erdos1160.RegularTerminalCoreFreeCoverage

import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # A uniform lower bound on the surviving terminal orders -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Every positive terminal order below 8192 fits the regular census on every high row. -/
theorem affordable_regular_terminal_of_card_lt_8192 {n m : ℕ} (hn : 0 < n) (hnm : n < 2 ^ m)
    (hs : 165 ≤ (oddPart n).log2) (D : FiniteGrp.{0}) (hD : Nat.card D < 8192) :
    HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m) D := by
  let a := n.factorization 2
  let t := m - (a + 1)
  have hstep : a + (oddPart n).log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq
      (two_pow_mul_oddPart n)).trans_lt hnm
  have ht : 165 ≤ t := by dsimp [t]; omega
  have hlog : (Nat.card D).log2 < 13 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.log2_self_le Nat.card_pos.ne').trans_lt hD
  apply hasAffordableTerminalOrder_of_bits D
  have hsize : Nat.card D * ((Nat.card D).log2 + 1) ^ 2 ≤ 8191 * 13 ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  refine hsize.trans ?_
  change 8191 * 13 ^ 2 ≤ (60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t) / 180
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 180)).mpr
  calc
    _ ≤ 60 * 165 ^ 3 := by decide
    _ ≤ 60 * t ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3)
    _ ≤ _ := Nat.le_add_right _ _

/-- Every uncounted group on a high row has radical-free terminal order at least 8192. -/
theorem card_terminal_ge_8192_of_wide_core_complement {rank : ℕ → ℕ} {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (h : ¬ highBinaryHeavyWideCoreClass rank m n G) : 8192 ≤ Nat.card (G ⧸ solvableRadical G) := by
  apply le_of_not_gt
  intro hd
  exact (terminal_obstructions_of_wide_core_complement hG hnm hs h).1
    (affordable_regular_terminal_of_card_lt_8192 (hG ▸ Nat.card_pos) hnm hs
      (FiniteGrp.of (G ⧸ solvableRadical G)) hd)

/-- The full budget covers every solvable radical over any terminal of order below 8192. -/
theorem mul_sum_radical_terminals_below_8192_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (fun G => Nat.card (G ⧸ solvableRadical G) < 8192) n) ≤ g (2 ^ m) := by
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_)) (mul_sum_affordable_regular_terminals_le hpower hM hbudget)
  intro n hn
  obtain ⟨hi, hs, _⟩ := mem_filter.mp hn
  obtain ⟨hnpos, hnm⟩ := mem_Ico.mp hi
  exact Higman.gWith_le_of_order_cover fun G _ h =>
    affordable_regular_terminal_of_card_lt_8192 hnpos hnm hs (FiniteGrp.of (G ⧸ solvableRadical G)) h

end Erdos1160

/-- info: 'Erdos1160.mul_sum_radical_terminals_below_8192_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_radical_terminals_below_8192_le
