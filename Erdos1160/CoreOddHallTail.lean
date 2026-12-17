module

public import Erdos1160.CoreOddHallArithmetic
public import Erdos1160.CoreOddHallRelativeCount
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.Reduction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contribution of a normal solvable odd Hall subgroup in the core quotient
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The count for the core quotient with a normal solvable odd Hall
subgroup fits a per-order share of the effective Higman bound. -/
private theorem mul_core_odd_hall_order_count_le {M C m L n : ℕ}
    (hpower : PowerUpperBound M C) (hm : 336 ≤ m) (hM : 3 * M ≤ m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 1 ≤ n) (hnm : n < 2 ^ m) (hq : 33 ≤ oddPart n) :
    L * 2 ^ m * gWith (HasNormalSolvableHallInBinaryCoreQuotient (oddPart n)) n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let q := oddPart n
  let s := m - a
  let t := m - (a + 1)
  let w : ℝ := (a : ℝ) ^ 2 + a + 2 * a * s + (s : ℝ) ^ 3 / 15 + 3 / 2 * s
  have htwo : (0 : ℝ) < 2 := by norm_num
  have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
  have hqOdd : Odd q := odd_oddPart (by omega : n ≠ 0)
  have ha6 : a + 6 ≤ m := by
    have hq32 : 2 ^ 5 ≤ q := by omega
    have hlt : 2 ^ (a + 5) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ hq32).trans_lt (heq.symm ▸ hnm)
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt
    omega
  have hsa : a + s = m := Nat.add_sub_of_le (by omega)
  have hta : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hts : t + 1 = s := by dsimp [s, t]; omega
  have hqexp : q ≤ 2 ^ s := by
    have h : 2 ^ a * q < 2 ^ a * 2 ^ s := by rw [heq, ← pow_add, hsa]; exact hnm
    exact (Nat.lt_of_mul_lt_mul_left h).le
  have hlog₀ : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  have hlogs : Real.logb 2 q ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hqexp
  have hoddCount : (gWith (fun H => Group.IsSolvable H) q : ℝ) ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 3 / 15 + 3 / 2 * s) := by
    refine (odd_solvable_count_le_log_cubic_of_relator_fibers oddElementaryRelatorFiberBound hqOdd).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcubic := pow_le_pow_left₀ hlog₀ hlogs 3
    linarith only [hcubic, hlogs]
  have haction : (q : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (2 * (a : ℝ) * s) := by
    have hqr : (q : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hqexp
    calc
      _ ≤ ((2 : ℝ) ^ s) ^ (2 * a) := pow_le_pow_left₀ (by positivity) hqr _
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; congr 1; ring
  have hclass := gWith_normal_solvable_hall_in_binary_core_le (a := a) hqOdd
  rw [heq] at hclass
  have hcount : (gWith (HasNormalSolvableHallInBinaryCoreQuotient q) n : ℝ) ≤
      (g (2 ^ a) : ℝ) * (2 : ℝ) ^ w := by
    have hsize : (a : ℝ) + 1 ≤ (2 : ℝ) ^ (a : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.succ_le_of_lt (show a < 2 ^ a from Nat.lt_two_pow_self))
    calc
      _ ≤ ((a : ℝ) + 1) * ((g (2 ^ a) : ℝ) * gWith (fun H => Group.IsSolvable H) q *
          (2 : ℝ) ^ (a ^ 2) * (q : ℝ) ^ (2 * a)) := by exact_mod_cast hclass
      _ ≤ (2 : ℝ) ^ (a : ℝ) * ((g (2 ^ a) : ℝ) *
          (2 : ℝ) ^ ((s : ℝ) ^ 3 / 15 + 3 / 2 * s) * (2 : ℝ) ^ (a ^ 2) *
          (2 : ℝ) ^ (2 * (a : ℝ) * s)) := by gcongr
      _ = (g (2 ^ a) : ℝ) * ((2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ ((a : ℝ) ^ 2) *
          (2 : ℝ) ^ (2 * (a : ℝ) * s) * (2 : ℝ) ^ ((s : ℝ) ^ 3 / 15 + 3 / 2 * s)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (a ^ 2), Nat.cast_pow]
        ring
      _ = _ := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 2
        dsimp [w]
        ring
  obtain ⟨e, he, hgap⟩ : ∃ e : ℝ, (g (2 ^ a) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + w + 2 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hacut : M ≤ a + 1
    · refine ⟨higmanExponent (a + 1), ?_, ?_⟩
      · exact (hpower a hacut).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ (a : ℝ) by positivity]))
          (by positivity))
      · have h := higmanExponent_relative_odd_hall_high a t (by omega) (by omega)
        have htsR : (t : ℝ) + 1 = s := by exact_mod_cast hts
        have htaR : (a : ℝ) + 1 + t = m := by exact_mod_cast hta
        rw [hta, htsR, htaR] at h
        dsimp [w]
        linarith only [h]
    · have hcut : M - 1 + 1 = M := by omega
      have hmono : (g (2 ^ a) : ℝ) ≤ g (2 ^ (M - 1)) := by
        exact_mod_cast g_pow_mono (show a ≤ M - 1 by omega)
      have hupper := hpower (M - 1) (by omega)
      rw [hcut] at hupper
      refine ⟨higmanExponent M, hmono.trans (hupper.trans ?_), ?_⟩
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [show 0 ≤ ((M - 1 : ℕ) : ℝ) by positivity])) (by positivity)
      · have h := higmanExponent_relative_odd_hall_plateau (a := a) (M := M) (m := m) (s := (s : ℝ))
          hm hM (by omega) (by positivity) (by exact_mod_cast (Nat.sub_le m a))
        dsimp [w]
        linarith only [h]
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hweighted : (gWith (HasNormalSolvableHallInBinaryCoreQuotient q) n : ℝ) ≤
      C * (2 : ℝ) ^ (e + w) := by
    apply hcount.trans
    rw [Real.rpow_add htwo e w, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
      gWith (HasNormalSolvableHallInBinaryCoreQuotient q) n ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (e + w)) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (e + w)) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (e + w)) := by
        exact mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ (e + w + 2 * (m : ℝ)) := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

open Classical in
/-- The core quotient with a normal solvable odd Hall subgroup fits any
fixed share of the large odd-part tail above the stated cutoff. -/
theorem mul_sum_core_odd_hall_classes_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 336 ≤ m) (hM : 3 * M ≤ m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (HasNormalSolvableHallInBinaryCoreQuotient (oddPart n)) n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 33 ≤ oddPart n
  let f (n : ℕ) := gWith (HasNormalSolvableHallInBinaryCoreQuotient (oddPart n)) n
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn', hodd⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hn'
      exact mul_core_odd_hall_order_count_le hpower hm hM hbudget hn1 hnm hodd
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.mul_sum_core_odd_hall_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_core_odd_hall_classes_le
