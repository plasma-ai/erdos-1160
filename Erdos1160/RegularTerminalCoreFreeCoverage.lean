module

public import Erdos1160.OddAutomorphismBinaryCube
public import Erdos1160.RegularTerminalBitHeadroom
public import Erdos1160.TallRegularTerminalCoverage

import all Erdos1160.StrictHighSocleExcessRemainder
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # All affordable regular terminal groups on high binary-heavy rows -/

@[expose] public section

open Finset

namespace Erdos1160

local instance regularTerminalCoveragePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The odd radical action absorbs every radical quotient whose binary exponent fits
one third of the remaining height, independently of its simple factors. -/
theorem hasSmallTwoPartCoreQuotient_of_terminal_binary_third {n t : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hs : (oddPart n).log2 ≤ t)
    (hD : ordProj[2] (Nat.card (G ⧸ solvableRadical G)) ≤ 2 ^ (t / 3)) :
    HasSmallTwoPartCoreQuotient (2 * t + 1) G := by
  let T : Sylow 2 G := default
  let Q := G ⧸ T.normalCore
  let R := solvableRadical Q
  let D := Q ⧸ R
  let q := oddPart n
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hodd := odd_oddPart hn.ne'
  have hcard := hG.trans (two_pow_mul_oddPart n).symm
  obtain ⟨u, _, hu, _⟩ := exists_card_sylow_core_quotient T hcard hodd.not_two_dvd_nat
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have e : D ≃* (G ⧸ solvableRadical G) := quotientSolvableRadicalEquiv T.normalCore
  have hDb : ordProj[2] (Nat.card D) ≤ 2 ^ (t / 3) := by rw [Nat.card_congr e.toEquiv]; exact hD
  obtain ⟨H, _, hoddH, hRA, _⟩ := exists_odd_radical_subgroup_covering_binary T
  have hHq : Nat.card H ∣ q := by
    apply ((Nat.coprime_two_right.mpr hoddH).pow_right u).dvd_of_dvd_mul_left
    change Nat.card H ∣ 2 ^ u * oddPart n
    rw [← hu]
    exact H.card_subgroup_dvd_card.trans R.card_subgroup_dvd_card
  let P : Sylow 2 (MulAut H) := default
  have hR : (ordProj[2] (Nat.card R)) ^ 3 ≤ q ^ 5 := by
    have hP := card_sylow_two_mulAut_odd_solvable_cube_le hoddH P
    rw [P.card_eq_multiplicity] at hP
    exact ((Nat.pow_le_pow_left hRA 3).trans hP).trans (Nat.pow_le_pow_left (Nat.le_of_dvd hodd.pos hHq) 5)
  have hQ : Nat.card Q = Nat.card D * Nat.card R := R.card_eq_card_quotient_mul_card_subgroup
  have hexp : 3 * (Nat.card Q).factorization 2 < 3 * (t / 3) + 5 * (t + 1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have hq : q < 2 ^ (t + 1) := Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hs 1))
    calc
      2 ^ (3 * (Nat.card Q).factorization 2) = (ordProj[2] (Nat.card Q)) ^ 3 := by
        rw [Nat.mul_comm 3, pow_mul]
      _ = (ordProj[2] (Nat.card D)) ^ 3 * (ordProj[2] (Nat.card R)) ^ 3 := by
        rw [hQ, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne', mul_pow]
      _ ≤ (2 ^ (t / 3)) ^ 3 * q ^ 5 := Nat.mul_le_mul (Nat.pow_le_pow_left hDb 3) hR
      _ < (2 ^ (t / 3)) ^ 3 * (2 ^ (t + 1)) ^ 5 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq (by decide)) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  exact ⟨T, (show (Nat.card Q).factorization 2 ≤ 2 * t + 1 by omega)⟩

/-- The complete regular terminal census guarantees the core cutoff on every high row. -/
theorem hasSmallTwoPartCoreQuotient_of_affordable_regular {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (hD : HasSolvableRadicalQuotientIn (HasAffordableTerminalOrder
      (highSocleExcessBits (n.factorization 2) m)) G) :
    HasSmallTwoPartCoreQuotient (highSocleCoreCutoff (n.factorization 2) m) G := by
  let a := n.factorization 2
  let t := m - (a + 1)
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  have hn : 0 < n := hG ▸ Nat.card_pos
  have hstep : a + (oddPart n).log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq
      (two_pow_mul_oddPart n)).trans_lt hnm
  have hst : (oddPart n).log2 ≤ t := Nat.le_sub_of_add_le (by omega)
  by_cases ha : 16 * t ≤ a
  · exact hasSmallTwoPartCoreQuotient_of_tall_affordable_regular hG hnm hs ha hD
  · have hsize := card_affordable_terminal_le_two_pow_third D hD (hs.trans hst) (by omega : a ≤ 16 * t)
    obtain ⟨T, hT⟩ := hasSmallTwoPartCoreQuotient_of_terminal_binary_third hG hst
      ((Nat.ordProj_le 2 Nat.card_pos.ne').trans hsize)
    exact ⟨T, hT.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- The full high-row bound for all solvable radicals with affordable regular terminal group. -/
theorem mul_sum_affordable_regular_terminals_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn (HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m))) n) ≤
        g (2 ^ m) := by
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_)) (mul_sum_wide_core_socle_regular_orders_le hpower hM hbudget)
  intro n hn
  obtain ⟨hi, hs, _⟩ := mem_filter.mp hn
  apply Higman.gWith_le_of_order_cover
  intro G hG h
  exact ⟨hasSmallTwoPartCoreQuotient_of_affordable_regular hG (mem_Ico.mp hi).2 hs h, h⟩

/-- Outside the seven counted families, every regular terminal census exceeds the full
allowance. An affordable normalizer profile forces an exceptional actual simple factor. -/
theorem terminal_obstructions_of_wide_core_complement {rank : ℕ → ℕ} {n m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (h : ¬ highBinaryHeavyWideCoreClass rank m n G) :
    let b := highSocleExcessBits (n.factorization 2) m
    let U := highSocleCoreCutoff (n.factorization 2) m
    let D := FiniteGrp.of (G ⧸ solvableRadical G)
    ¬ HasAffordableTerminalOrder b D ∧
      (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus b D →
        HasExceptionalBinarySocleFactor (U - (2 * (oddPart n).log2 + 1)) D) := by
  constructor
  · intro hD
    exact h (Or.inr (Or.inr (Or.inr
      ⟨hasSmallTwoPartCoreQuotient_of_affordable_regular hG hnm hs hD, hD⟩)))
  · intro hp
    rcases (tall_regular_or_exceptional_of_wide_core_complement hG hnm hs h).1 with
      ⟨hc, _⟩ | he
    · exact (hc hp).elim
    · exact he

end Erdos1160

/-- info: 'Erdos1160.mul_sum_affordable_regular_terminals_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_affordable_regular_terminals_le
