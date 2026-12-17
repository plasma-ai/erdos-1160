module

public import Erdos1160.RankKernelSingleStepCount
public import Erdos1160.ScalarRootRankDescendants
public import Erdos1160.TruncatedPowerUpperBound
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.TwoGroupExtremeRanks
import all Erdos1160.TwoGroupExtremeRanks

/-!
# Extreme generating ranks at the start of the effective power bound
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The exponent in the index-two descent bound for one generating rank. -/
def singleStepRankBits (n d : ℕ) : ℕ :=
  (n - d) * (d + 1).choose 2 + d * (n - d).choose 2

/-- Any collection of small rank exponents in rows below 64 costs six bits to sum. -/
theorem gWith_singleStepRankBits_le (n b : ℕ) (hn : n < 64) :
    gWith (fun G => singleStepRankBits n (Group.rank G) ≤ b) (2 ^ n) ≤ 2 ^ (6 + b) := by
  classical
  let I := {d : Fin (n + 1) // singleStepRankBits n d.val ≤ b}
  let Q (d : I) (G : FiniteGrp.{0}) := Group.rank G = d.1.val
  have hc : gWith (fun G => singleStepRankBits n (Group.rank G) ≤ b) (2 ^ n) ≤
      ∑ d : I, gWith (Q d) (2 ^ n) :=
    Higman.gWith_le_sum_of_order_cover Q fun G hG h => ⟨⟨⟨Group.rank G,
      Nat.lt_succ_of_le (rank_le_order_exponent n G hG)⟩, h⟩, rfl⟩
  have hi : Fintype.card I ≤ 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Finite.card_subtype_le _).trans ((Nat.card_fin (n + 1)).le.trans (by omega))
  apply hc.trans
  calc
    _ ≤ ∑ _d : I, (2 : ℕ) ^ b := by
      apply sum_le_sum
      intro d _
      have he : d.1.val + (n - d.1.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ d.1.isLt)
      exact (he ▸ rank_two_group_classes_singleStep_le d.1.val (n - d.1.val)).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) d.2)
    _ = Fintype.card I * 2 ^ b := by simp
    _ ≤ 2 ^ 6 * 2 ^ b := Nat.mul_le_mul_right _ hi
    _ = _ := (pow_add _ _ _).symm

private theorem extremeRanks_rowCheck :
    ∀ n < 64, 47 ≤ n → ∀ d < n + 1, (6 * d ≤ n ∨ 5 * n ≤ 6 * d) →
      (n ≠ 48 ∨ (d ≠ 8 ∧ d ≠ 40)) →
      8 + singleStepRankBits n d ≤ twoGroupBound n / 4 := by
  have hc : ∀ i : Fin 17, ∀ j : Fin 64,
      let n := 47 + i.val
      let d := j.val
      d ≤ n → (6 * d ≤ n ∨ 5 * n ≤ 6 * d) →
      (n ≠ 48 ∨ (d ≠ 8 ∧ d ≠ 40)) → 8 + singleStepRankBits n d ≤ twoGroupBound n / 4 := by
    decide +kernel
  intro n hn hlo d hd
  have hh := hc ⟨n - 47, by omega⟩ ⟨d, by omega⟩
  dsimp only at hh
  rw [show 47 + (n - 47) = n by omega] at hh
  exact hh (by omega)

/-- The extreme ranks use at most one quarter of the integer-bit budget in rows 47 through 63,
apart from the two boundary ranks 8 and 40 in row 48. -/
private theorem finite_dyadic_extreme_ranks_except_two_le {n : ℕ} (hn : 47 ≤ n) (hn' : n < 64) :
    gWith (fun G => (6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) ∧
      (n ≠ 48 ∨ (Group.rank G ≠ 8 ∧ Group.rank G ≠ 40))) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 2) := by
  let B := twoGroupBound n / 4
  have hB : 8 ≤ B :=
    Nat.le_trans (Nat.le_add_right 8 _)
      (extremeRanks_rowCheck n hn' hn 0 (by omega) (Or.inl (by omega)) (Or.inr (by decide)))
  apply (Higman.gWith_le_of_order_cover (Q := fun G => singleStepRankBits n (Group.rank G) ≤ B - 8)
    (fun G hG hp => ?_)).trans
  · exact (gWith_singleStepRankBits_le n (B - 8) hn').trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by change 6 + (B - 8) ≤ B - 2; omega))
  · have h := extremeRanks_rowCheck n hn' hn (Group.rank G)
      (Nat.lt_succ_of_le (rank_le_order_exponent n G hG)) hp.1 hp.2
    change 8 + singleStepRankBits n (Group.rank G) ≤ B at h
    omega

set_option exponentiation.threshold 8192 in
private theorem twoExceptionalRanks48 :
    gWith (fun G => Group.rank G = 8 ∨ Group.rank G = 40) (2 ^ 48) ≤
      2 ^ (twoGroupBound 48 / 4 - 2) := by
  let b := twoGroupBound 48 / 4 - 3
  have hb : b = 7656 := by decide
  have h8 : gWith (fun G => Group.rank G = 8) (2 ^ 48) ≤ 2 ^ b := by
    apply (rank_two_group_classes_scalarRoot_le 8 39).trans
    rw [hb, Nat.mul_assoc, ← pow_add]
    calc
      _ ≤ (2 : ℕ) ^ 3 * 2 ^ (8 + (39 * ((9 : ℕ).choose 2 + 8) + 8 * (39 : ℕ).choose 2)) :=
        Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); decide
  have h40 : gWith (fun G => Group.rank G = 40) (2 ^ 48) ≤ 2 ^ b := by
    apply (rank_two_group_classes_scalarRoot_le 40 7).trans
    rw [hb, Nat.mul_assoc, ← pow_add]
    calc
      _ ≤ (2 : ℕ) ^ 5 * 2 ^ (40 + (7 * ((41 : ℕ).choose 2 + 40) + 40 * (7 : ℕ).choose 2)) :=
        Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); decide
  have hc : gWith (fun G => Group.rank G = 8 ∨ Group.rank G = 40) (2 ^ 48) ≤
      gWith (fun G => Group.rank G = 8) (2 ^ 48) + gWith (fun G => Group.rank G = 40) (2 ^ 48) := by
    apply le_trans _ (Set.ncard_union_le _ _)
    apply Set.ncard_le_ncard _ ((classesWith_finite _ _).union (classesWith_finite _ _))
    rintro _ ⟨G, ⟨hG, h | h⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  exact hc.trans ((Nat.add_le_add h8 h40).trans_eq (by
    rw [show twoGroupBound 48 / 4 - 2 = b + 1 by decide, pow_succ, Nat.mul_two]))

/-- The two extreme rank ranges together use at most half the integer-bit table
budget in every row from 47 through 63. -/
theorem finite_dyadic_extreme_ranks_le {n : ℕ} (hn : 47 ≤ n) (hn' : n < 64) :
    gWith (fun G => 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 1) := by
  have hsmall := finite_dyadic_extreme_ranks_except_two_le hn hn'
  by_cases hn48 : n = 48
  · subst n
    apply le_trans _ ((Nat.add_le_add hsmall twoExceptionalRanks48).trans_eq (by
      rw [show twoGroupBound 48 / 4 - 1 = (twoGroupBound 48 / 4 - 2) + 1 by decide,
        pow_succ, Nat.mul_two]))
    apply le_trans _ (Set.ncard_union_le _ _)
    apply Set.ncard_le_ncard _ ((classesWith_finite _ _).union (classesWith_finite _ _))
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    by_cases he : Group.rank G = 8 ∨ Group.rank G = 40
    · exact Or.inr ⟨G, ⟨hG, he⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h, Or.inr (not_or.mp he)⟩, rfl⟩
  · exact (Higman.gWith_le_of_order_cover (fun G _ h => ⟨h, Or.inl hn48⟩)).trans
      (hsmall.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The full extreme-rank term in the effective power bound holds from exponent 55. -/
theorem extreme_rank_two_group_classes_le_of_fifty_five (n : ℕ) (hn : 55 ≤ n) :
    (gWith (fun G => 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  by_cases h : 64 ≤ n
  · exact extreme_rank_two_group_classes_le n h
  have hnat := finite_dyadic_extreme_ranks_le (n := n) (by omega) (by omega)
  have hexp : ((twoGroupBound n / 4 - 1 : ℕ) : ℝ) ≤ (twoGroupBound n : ℝ) / 4 := by
    have he : (twoGroupBound n / 4 - 1) * 4 ≤ twoGroupBound n :=
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ 4)
    have he' : ((twoGroupBound n / 4 - 1 : ℕ) : ℝ) * 4 ≤ twoGroupBound n := by exact_mod_cast he
    linarith
  calc
    _ ≤ ((2 ^ (twoGroupBound n / 4 - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((twoGroupBound n / 4 - 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hexp.trans (twoGroupBound_quarter_le_higman_sub_of_truncated_range hn (by omega)))

end Erdos1160

/-- info: 'Erdos1160.finite_dyadic_extreme_ranks_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finite_dyadic_extreme_ranks_le

/-- info: 'Erdos1160.extreme_rank_two_group_classes_le_of_fifty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.extreme_rank_two_group_classes_le_of_fifty_five
