module

public import Erdos1160.BinaryHeavyCoreLogBudget
public import Erdos1160.ChiefFactorWeight
public import Erdos1160.SmallTwoPartCoreQuotientCount

import all Erdos1160.ChiefFactorLogBound
import Erdos1160.OddPrimeActionBudget
import Erdos1160.OddParts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The binary-heavy coefficient for quotients with a small binary part
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem chiefFactorEnvelope_mul_order_log_le_of_small_binary {u q t : ℕ}
    (hq : Odd q) (ht : 165 ≤ t) (hu : u ≤ 2 * t + 1) (hqbound : q ≤ 2 ^ (t + 1)) :
    Real.logb 2 ((2 ^ u * q * chiefFactorEnvelope (2 ^ u * q) : ℕ) : ℝ) ≤
      (u : ℝ) ^ 3 / 6 + (t : ℝ) ^ 3 / 15 + 18 * (t : ℝ) ^ 2 := by
  let L := Real.logb 2 q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq.pos)
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hq1
  have hL : L ≤ (t : ℝ) + 1 := by
    rw [show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by simp]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
      (by rw [Real.rpow_natCast]; exact_mod_cast hqbound)
  have hqorder : 0 < 2 ^ u * q := Nat.mul_pos (Nat.two_pow_pos u) hq.pos
  have henv := chiefFactorEnvelope_log_le (a := u) hq
  have hht : (165 : ℝ) ≤ t := by exact_mod_cast ht
  have huu : (u : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast hu
  have hcub := pow_le_pow_left₀ hL0 hL 3
  have hsquare : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ t by positivity)
      (show (0 : ℝ) ≤ (t : ℝ) - 1 by linarith only [hht])]
  have hcube : L ^ 3 / 15 ≤ (t : ℝ) ^ 3 / 15 + (t : ℝ) ^ 2 := by
    nlinarith only [hcub, hsquare, hht]
  have hpr := mul_le_mul
    (show (u : ℝ) + 2 / 3 * L ≤ 8 / 3 * (t : ℝ) + 5 / 3 by linarith only [hL, huu])
    (show (u : ℝ) + L ≤ 3 * (t : ℝ) + 2 by linarith only [hL, huu])
    (add_nonneg (by positivity) hL0) (by positivity)
  have hquad : 2 * ((u : ℝ) + 2 / 3 * L) * ((u : ℝ) + L) + ((u : ℝ) + L) ≤ 17 * (t : ℝ) ^ 2 := by
    have hsmall := mul_le_mul_of_nonneg_right hht (show (0 : ℝ) ≤ t by positivity)
    nlinarith only [hpr, hL, huu, hsmall, hht]
  have hR : (0 : ℝ) < ((2 ^ u * q : ℕ) : ℝ) := by exact_mod_cast hqorder
  have hE : (0 : ℝ) < chiefFactorEnvelope (2 ^ u * q) := by
    exact_mod_cast chiefFactorEnvelope_pos hqorder
  rw [Nat.cast_mul, Real.logb_mul hR.ne' hE.ne', logb_two_pow_mul u q hq.pos.ne']
  change (u : ℝ) + L + Real.logb 2 (chiefFactorEnvelope (2 ^ u * q)) ≤ _
  change Real.logb 2 (chiefFactorEnvelope (2 ^ u * q)) ≤
    (u : ℝ) ^ 3 / 6 + L ^ 3 / 15 + 2 * ((u : ℝ) + 2 / 3 * L) * ((u : ℝ) + L) at henv
  linarith only [henv, hcube, hquad]

/-- A restricted quotient census below the chief-factor envelope fits the Higman increment for
large odd parts and binary-heavy orders when the quotient has small binary part. -/
theorem binary_heavy_restricted_core_coefficient_le (F : ℕ → ℕ) {a q m : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2)
    (hm : 2 ^ a * q < 2 ^ m) (hheavy : 5 * m < 7 * a)
    (hcount : ∀ n, 0 < n → F n ≤ n * chiefFactorEnvelope n) :
    ((∑ u ∈ range (min a (2 * q.log2 + 1) + 1), F (2 ^ u * q) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
  let s := q.log2
  let t := m - (a + 1)
  let D := range (min a (2 * s + 1) + 1)
  let B := higmanExponent m - higmanExponent (a + 1) - 2 * m - a
  have hstep : a + s < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_lt hm
  have hmt : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hst : s ≤ t := by omega
  have ht : 165 ≤ t := hs.trans hst
  have htop : 5 * t ≤ 2 * a := by omega
  have hqbound : q ≤ 2 ^ (t + 1) :=
    Nat.lt_log2_self.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right hst 1))
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  let c (u : ℕ) := a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length
  have hterms (u : ℕ) (hu : u ∈ D) :
      ((F (2 ^ u * q) * 2 ^ c u : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    have huMin : u ≤ min a (2 * s + 1) := Nat.le_of_lt_succ (mem_range.mp hu)
    have hua : u ≤ a := huMin.trans (min_le_left _ _)
    have hut : u ≤ 2 * t + 1 := (huMin.trans (min_le_right _ _)).trans (by omega)
    have hutR : (u : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast hut
    have hP : 0 < 2 ^ u * q := Nat.mul_pos (Nat.two_pow_pos u) hq.pos
    let e := (u : ℝ) ^ 3 / 6 + (t : ℝ) ^ 3 / 15 + 18 * (t : ℝ) ^ 2
    have hQ : (F (2 ^ u * q) : ℝ) ≤ (2 : ℝ) ^ e := by
      refine (by exact_mod_cast hcount _ hP :
        (F (2 ^ u * q) : ℝ) ≤ ((2 ^ u * q * chiefFactorEnvelope (2 ^ u * q) : ℕ) : ℝ)).trans ?_
      have hprod : (0 : ℝ) < ((2 ^ u * q * chiefFactorEnvelope (2 ^ u * q) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hP (chiefFactorEnvelope_pos hP)
      exact (Real.logb_le_iff_le_rpow (by norm_num) hprod).mp
        (chiefFactorEnvelope_mul_order_log_le_of_small_binary hq ht hut hqbound)
    have hActNat := odd_prime_action_exponent_le (r := a - u) hq hs
    have hAct : (5 : ℝ) * ((a - u : ℕ) ^ 2 * q.primeFactors.card +
        2 * (a - u : ℕ) * q.primeFactorsList.length) ≤
        (s : ℝ) * ((a - u : ℕ) ^ 2 + 10 * (a - u : ℕ)) := by exact_mod_cast hActNat
    push_cast [Nat.cast_sub hua] at hAct
    have hca : (c u : ℝ) ≤ ((a : ℝ) - u) ^ 2 * t / 5 + 5 * (a : ℝ) * t := by
      have hu0 : (0 : ℝ) ≤ u := by positivity
      have ht0 : (0 : ℝ) ≤ t := by positivity
      have ha0 : (0 : ℝ) ≤ a := by positivity
      have hasub0 : (0 : ℝ) ≤ (a : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast hua)
      have hsub := mul_le_mul_of_nonneg_right (sub_le_self (a : ℝ) hu0) ht0
      have hlinear := mul_le_mul_of_nonneg_left hstR hasub0
      have hquadratic := mul_le_mul_of_nonneg_right hstR (sq_nonneg ((a : ℝ) - u))
      have hmark := mul_le_mul_of_nonneg_left
        (show (u : ℝ) ≤ 3 * (t : ℝ) by linarith only [hutR, show (1 : ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega)]) ha0
      dsimp [c]
      push_cast [Nat.cast_sub hua]
      nlinarith only [hAct, hsub, hlinear, hquadratic, hmark]
    have hgap := higmanExponent_core_binary_heavy_log_budget_of_odd_log a t u ht htop hut
    rw [hmt] at hgap
    have hmR : (a : ℝ) + t + 1 = m := by
      exact_mod_cast (show a + t + 1 = m by omega)
    rw [show (a : ℝ) + (t : ℝ) + 1 = m from hmR] at hgap
    have hcoef : e + (c u : ℝ) ≤ B := by
      dsimp [e, B]
      linarith only [hca, hgap]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc
      _ ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ (c u : ℝ) :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (2 : ℝ) ^ (e + (c u : ℝ)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcoef
  have hsize : D.card ≤ 2 ^ a := by
    change (range (min a (2 * s + 1) + 1)).card ≤ 2 ^ a
    rw [card_range]
    exact (Nat.add_le_add_right (min_le_left a (2 * s + 1)) 1).trans
      (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ D, (2 : ℝ) ^ B := sum_le_sum hterms
    _ = D.card * (2 : ℝ) ^ B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [B]
      ring

/-- The relative Sylow and quotient count fits the Higman increment for
large odd parts and binary-heavy orders when the quotient has small binary part. -/
theorem binary_heavy_small_core_coefficient_le_of_odd_log {a q m : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2)
    (hm : 2 ^ a * q < 2 ^ m) (hheavy : 5 * m < 7 * a)
    (hcount : ∀ n, 0 < n → g n ≤ n * chiefFactorEnvelope n) :
    ((∑ u ∈ range (min a (2 * q.log2 + 1) + 1), g (2 ^ u * q) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
  binary_heavy_restricted_core_coefficient_le g hq hs hm hheavy hcount

/-- The coefficient estimate at the original core cutoff. -/
theorem binary_heavy_small_core_coefficient_le {a q m : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2) (_ha : 1000 ≤ a)
    (hm : 2 ^ a * q < 2 ^ m) (hheavy : 5 * m < 7 * a)
    (hcount : ∀ n, 0 < n → g n ≤ n * chiefFactorEnvelope n) :
    ((∑ u ∈ range (min a (2 * q.log2 + 1) + 1), g (2 ^ u * q) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
  binary_heavy_small_core_coefficient_le_of_odd_log hq hs hm hheavy hcount

end Erdos1160

/-- info: 'Erdos1160.binary_heavy_small_core_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_heavy_small_core_coefficient_le
