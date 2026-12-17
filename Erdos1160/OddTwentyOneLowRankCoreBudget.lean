module

public import Erdos1160.Hypotheses

import all Erdos1160.OddTwentyOneOrder1344RobustBudget
import all Erdos1160.OddPartTwentySevenCountBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eventual allowance for lower-rank cores at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- The uniform weight includes the quotient classes, quotient maps,
Hall actions, and the transitions for all possible binary quotients. -/
def oddTwentyOneLowRankCoreWeight (a : ℕ) : ℕ := 5 * a * a / 6 + 398 * a + 1325

private theorem oddTwentyOneLowRankCoreWeight_real_le (a : ℕ) :
    (oddTwentyOneLowRankCoreWeight a : ℝ) ≤ 5 / 6 * (a : ℝ) ^ 2 + 398 * a + 1325 := by
  have hd : ((5 * a * a / 6 : ℕ) : ℝ) * 6 ≤ 5 * (a : ℝ) * a := by
    exact_mod_cast Nat.div_mul_le_self (5 * a * a) 6
  simp only [oddTwentyOneLowRankCoreWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [hd]

private theorem low_rank_odd_twenty_one_presentation_gap {m a : ℕ}
    (hm : 12000 ≤ m) (ha : 10 * a ≤ 7 * m) :
    ((a + 1).choose 3 : ℝ) + (oddTwentyOneLowRankCoreWeight a : ℝ) + 3 * (m : ℝ) ≤
      higmanExponent m := by
  let A : ℝ := a
  let M : ℝ := m
  have hA0 : 0 ≤ A := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hM : 12000 ≤ M := by
    dsimp only [M]
    exact_mod_cast hm
  have hAM : A ≤ 7 * M / 10 := by
    have h : 10 * A ≤ 7 * M := by
      dsimp only [A, M]
      exact_mod_cast ha
    linarith only [h]
  have hAM' : A ≤ M := by linarith only [hAM, hM0]
  have hA2 := pow_le_pow_left₀ hA0 hAM' 2
  have hA3 := pow_le_pow_left₀ hA0 hAM 3
  have hc : ((a + 1).choose 3 : ℝ) ≤ A ^ 3 / 6 := choose_three_le_cube_div a
  have hw : (oddTwentyOneLowRankCoreWeight a : ℝ) ≤ 5 / 6 * A ^ 2 + 398 * A + 1325 :=
    oddTwentyOneLowRankCoreWeight_real_le a
  calc
    _ ≤ 343 / 6000 * M ^ 3 + 5 / 6 * M ^ 2 + 401 * M + 1325 := by
      nlinarith only [hc, hw, hA2, hA3, hAM']
    _ ≤ _ := by
      change 343 / 6000 * M ^ 3 + 5 / 6 * M ^ 2 + 401 * M + 1325 ≤
        2 / 27 * M ^ 3 - 4 / 9 * M ^ 2 + 2 / 9 * M - 2
      have hs : 0 ≤ M - 12000 := sub_nonneg.mpr hM
      nlinarith only [hs, sq_nonneg (M - 12000), mul_nonneg hs (sq_nonneg (M - 12000))]

private theorem low_rank_odd_twenty_one_higman_gap {m a s : ℕ}
    (hm : 12000 ≤ m) (hmas : m = a + s) (ha : 7 * m ≤ 10 * a) (hs : 5 ≤ s) :
    higmanExponent (a + 1) - (a : ℝ) + (oddTwentyOneLowRankCoreWeight a : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let A : ℝ := a
  let S : ℝ := s
  have hA : 8400 ≤ A := by
    dsimp only [A]
    exact_mod_cast (show 8400 ≤ a by omega)
  have hA0 : 0 ≤ A := by positivity
  have hS : 5 ≤ S := by
    dsimp only [S]
    exact_mod_cast hs
  have hquad : 1 / 18 ≤ 2 / 9 * (S - 1) - 5 / 6 := by linarith only [hS]
  have hprod : 0 ≤ (S - 1) * (S - 3) :=
    mul_nonneg (by linarith only [hS]) (by linarith only [hS])
  have hlin : -400 ≤ 2 / 9 * (S - 1) * (S - 3) - 400 := by linarith only [hprod]
  have hconst : -1400 ≤ 2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) +
      2 / 9 * (S - 1) - 3 * S - 1325 := by
    have hx : 0 ≤ S - 5 := sub_nonneg.mpr hS
    nlinarith only [hx, sq_nonneg (S - 7), mul_nonneg hx (sq_nonneg (S - 5))]
  have hmargin : 0 ≤ A ^ 2 / 18 - 400 * A - 1400 := by
    nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hA) hA0]
  have hgap : 0 ≤ (2 / 9 * (S - 1) - 5 / 6) * A ^ 2 +
      (2 / 9 * (S - 1) * (S - 3) - 400) * A +
      (2 / 27 * (S ^ 3 - 1) - 4 / 9 * (S ^ 2 - 1) + 2 / 9 * (S - 1) - 3 * S - 1325) := by
    have hq := mul_le_mul_of_nonneg_right hquad (sq_nonneg A)
    have hl := mul_le_mul_of_nonneg_right hlin hA0
    linarith only [hmargin, hq, hl, hconst]
  have hw := oddTwentyOneLowRankCoreWeight_real_le a
  apply le_trans ?_ (show higmanExponent (a + 1) - (a : ℝ) +
      (5 / 6 * (a : ℝ) ^ 2 + 398 * a + 1325) + 3 * (m : ℝ) ≤ higmanExponent m from ?_)
  · linarith only [hw]
  · apply sub_nonneg.mp
    have hmr : (m : ℝ) = (a : ℝ) + s := by exact_mod_cast hmas
    unfold higmanExponent
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hmr]
    convert hgap using 1
    ring

/-- The lower-rank weight fits the standard per-order allowance for
every exponent from twelve thousand. -/
theorem mul_odd_twenty_one_low_rank_core_count_le {M C a m L N : ℕ}
    (hpower : PowerUpperBound M C) (hm : 12000 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m)
    (hcount : N ≤ g (2 ^ a) * 2 ^ oddTwentyOneLowRankCoreWeight a) :
    L * 2 ^ m * N ≤ g (2 ^ m) := by
  have has : a + 5 ≤ m := by
    have h := (Nat.mul_le_mul_left (2 ^ a) (by decide : (2 : ℕ) ^ 4 ≤ 21)).trans_lt hn
    rw [← pow_add] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hsum : m = a + (m - a) := (Nat.add_sub_of_le (by omega : a ≤ m)).symm
  exact mul_odd_twenty_one_order1344_count_le_of_arithmetic hpower (by omega) hM hbudget hcount
    (low_rank_odd_twenty_one_presentation_gap hm)
    (fun ha => low_rank_odd_twenty_one_higman_gap hm hsum ha (by omega))

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_low_rank_core_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_low_rank_core_count_le
