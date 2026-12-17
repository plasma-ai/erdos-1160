module

public import Erdos1160.HighSocleExcessArithmetic
public import Erdos1160.BinaryHeavySmallCoreCoefficient
import all Erdos1160.BinaryHeavySmallCoreCoefficient
import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.OddPrimeActionBudget
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The binary-heavy coefficient with a row-dependent terminal count -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem wide_core_envelope_log_le {u q t : ℕ}
    (hq : Odd q) (ht : 165 ≤ t) (hqbound : q ≤ 2 ^ (t + 1)) :
    Real.logb 2 ((2 ^ u * q * chiefFactorEnvelope (2 ^ u * q) : ℕ) : ℝ) ≤
      (u : ℝ) ^ 3 / 6 + (t : ℝ) ^ 3 / 15 + 5 * (u : ℝ) ^ 2 + 8 * (t : ℝ) ^ 2 := by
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
  have hcub := pow_le_pow_left₀ hL0 hL 3
  have hsquare : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ t by positivity)
      (show (0 : ℝ) ≤ (t : ℝ) - 1 by linarith only [hht])]
  have hcube : L ^ 3 / 15 ≤ (t : ℝ) ^ 3 / 15 + (t : ℝ) ^ 2 := by
    nlinarith only [hcub, hsquare, hht]
  have hpr := mul_le_mul
    (show (u : ℝ) + 2 / 3 * L ≤ u + ((t : ℝ) + 1) by linarith only [hL, hL0])
    (show (u : ℝ) + L ≤ u + ((t : ℝ) + 1) by linarith only [hL])
    (add_nonneg (by positivity) hL0) (by positivity)
  have hquad : 2 * ((u : ℝ) + 2 / 3 * L) * ((u : ℝ) + L) + ((u : ℝ) + L) ≤
      5 * (u : ℝ) ^ 2 + 7 * (t : ℝ) ^ 2 := by
    have hsmall := mul_le_mul_of_nonneg_right hht (show (0 : ℝ) ≤ t by positivity)
    nlinarith only [hpr, sq_nonneg ((u : ℝ) - ((t : ℝ) + 1)),
      sq_nonneg ((u : ℝ) - 1 / 2), hL, hsmall, hht]
  have hR : (0 : ℝ) < ((2 ^ u * q : ℕ) : ℝ) := by exact_mod_cast hqorder
  have hE : (0 : ℝ) < chiefFactorEnvelope (2 ^ u * q) := by
    exact_mod_cast chiefFactorEnvelope_pos hqorder
  rw [Nat.cast_mul, Real.logb_mul hR.ne' hE.ne', logb_two_pow_mul u q hq.pos.ne']
  change (u : ℝ) + L + Real.logb 2 (chiefFactorEnvelope (2 ^ u * q)) ≤ _
  change Real.logb 2 (chiefFactorEnvelope (2 ^ u * q)) ≤
    (u : ℝ) ^ 3 / 6 + L ^ 3 / 15 + 2 * ((u : ℝ) + 2 / 3 * L) * ((u : ℝ) + L) at henv
  linarith only [henv, hcube, hquad]

/-- The dyadic height and the distinct odd prime count pay for larger Sylow core quotients. -/
def highSocleCoreCutoff (a m : ℕ) : ℕ :=
  let t := m - (a + 1)
  max (max (2 * t + 1) (Nat.sqrt (a * t)))
    (Nat.nthRoot 3 (a ^ 2 * t / (if 300 ≤ t then 8 else 32)))

theorem small_core_cutoff_le_highSocleCoreCutoff {a q m : ℕ} (hq : 0 < q)
    (hm : 2 ^ a * q < 2 ^ m) : 2 * q.log2 + 1 ≤ highSocleCoreCutoff a m := by
  have hstep : a + q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hq.ne')).trans_lt hm
  exact (show 2 * q.log2 + 1 ≤ 2 * (m - (a + 1)) + 1 by omega).trans
    ((le_max_left _ _).trans (le_max_left _ _))

private theorem wide_core_action_cost_le {a t u : ℝ}
    (ha : 0 ≤ a) (ht : 165 ≤ t) (hu : 0 ≤ u) (hua : u ≤ a)
    (htu : 2 * t ≤ u) (hsq : u ^ 2 ≤ a * t) :
    u ^ 3 / 6 + 5 * u ^ 2 + a * u + (a - u) ^ 2 * t / 5 ≤ a ^ 2 * t / 5 := by
  have hcube := mul_le_mul_of_nonneg_right hsq hu
  have hcross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hua hu)
    (show 0 ≤ t by linarith only [ht])
  have htwo := mul_le_mul_of_nonneg_left htu ha
  have hheight := mul_le_mul_of_nonneg_left ht (mul_nonneg ha hu)
  nlinarith only [hcube, hcross, htwo, hsq, hheight, mul_nonneg ha hu]

private theorem cubic_core_action_cost_le {a t u : ℝ} (ht : 165 ≤ t) (hu : 0 ≤ u)
    (hua : u ≤ a) (htu : 2 * t ≤ u) (hpow : 32 * u ^ 3 ≤ a ^ 2 * t) :
    u ^ 3 / 6 + 5 * u ^ 2 + a * u + 3 * a ^ 2 * t / 16 ≤ a ^ 2 * t / 5 := by
  have hdeg := mul_le_mul_of_nonneg_right
    (show (330 : ℝ) ≤ u by linarith only [ht, htu]) (sq_nonneg u)
  have hheight := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
  have hcross := mul_le_mul_of_nonneg_left hua (hu.trans hua)
  nlinarith only [hdeg, hheight, hcross, hpow, sq_nonneg a]

private theorem cubic_core_action_cost_le_of_large_height {a t u : ℝ} (ht : 300 ≤ t) (hu : 0 ≤ u)
    (hua : u ≤ a) (htu : 2 * t ≤ u) (hpow : 8 * u ^ 3 ≤ a ^ 2 * t) :
    u ^ 3 / 6 + 5 * u ^ 2 + a * u + a ^ 2 * t / 6 ≤ a ^ 2 * t / 5 := by
  have hdeg := mul_le_mul_of_nonneg_right
    (show (600 : ℝ) ≤ u by linarith only [ht, htu]) (sq_nonneg u)
  have hheight := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
  have hcross := mul_le_mul_of_nonneg_left hua (hu.trans hua)
  nlinarith only [hdeg, hheight, hcross, hpow, sq_nonneg a]

/-- A row-dependent factor above the chief-factor envelope fits the same Higman increment. -/
theorem high_socle_excess_coefficient_le_of_cutoff (F : ℕ → ℕ) {a q m U : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2)
    (hm : 2 ^ a * q < 2 ^ m) (hheavy : 5 * m < 7 * a)
    (hU : U ≤ highSocleCoreCutoff a m)
    (hcount : ∀ n, 0 < n → F n ≤ 2 ^ highSocleExcessBits a m * (n * chiefFactorEnvelope n)) :
    ((∑ u ∈ range (min a U + 1), F (2 ^ u * q) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
  let s := q.log2
  let t := m - (a + 1)
  let D := range (min a U + 1)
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
    have huMin : u ≤ min a U := Nat.le_of_lt_succ (mem_range.mp hu)
    have hua : u ≤ a := huMin.trans (min_le_left _ _)
    have htall : u ≤ max (max (2 * t + 1) (Nat.sqrt (a * t)))
        (Nat.nthRoot 3 (a ^ 2 * t / (if 300 ≤ t then 8 else 32))) :=
      (huMin.trans (min_le_right _ _)).trans hU
    have hP : 0 < 2 ^ u * q := Nat.mul_pos (Nat.two_pow_pos u) hq.pos
    let e := Real.logb 2 ((2 ^ u * q * chiefFactorEnvelope (2 ^ u * q) : ℕ) : ℝ)
    let b := highSocleExcessBits a m
    have hQ : (F (2 ^ u * q) : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) + e) := by
      let n := 2 ^ u * q
      have hprod : (0 : ℝ) < ((n * chiefFactorEnvelope n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hP (chiefFactorEnvelope_pos hP)
      have he : ((n * chiefFactorEnvelope n : ℕ) : ℝ) ≤ (2 : ℝ) ^ e :=
        (Real.logb_le_iff_le_rpow (by norm_num) hprod).mp le_rfl
      have hF : (F n : ℝ) ≤ (2 : ℝ) ^ b * ((n * chiefFactorEnvelope n : ℕ) : ℝ) := by
        exact_mod_cast hcount n hP
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      exact hF.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hActNat := odd_prime_action_exponent_le (r := a - u) hq hs
    have hAct : (5 : ℝ) * ((a - u : ℕ) ^ 2 * q.primeFactors.card +
        2 * (a - u : ℕ) * q.primeFactorsList.length) ≤
        (s : ℝ) * ((a - u : ℕ) ^ 2 + 10 * (a - u : ℕ)) := by exact_mod_cast hActNat
    push_cast [Nat.cast_sub hua] at hAct
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have huaR : (u : ℝ) ≤ a := by exact_mod_cast hua
    have hasub0 := sub_nonneg.mpr huaR
    have hsub := mul_le_mul_of_nonneg_right (sub_le_self (a : ℝ) hu0) ht0
    have hlinear := mul_le_mul_of_nonneg_left hstR hasub0
    have hquadratic := mul_le_mul_of_nonneg_right hstR (sq_nonneg ((a : ℝ) - u))
    have hca : (c u : ℝ) ≤ (a : ℝ) * u + ((a : ℝ) - u) ^ 2 * t / 5 + 2 * (a : ℝ) * t := by
      dsimp [c]
      push_cast [Nat.cast_sub hua]
      nlinarith only [hAct, hsub, hlinear, hquadratic]
    have hmR : (a : ℝ) + t + 1 = m := by
      exact_mod_cast (show a + t + 1 = m by omega)
    have hbits : (b : ℝ) ≤ (t : ℝ) ^ 3 / 3 + (2 * (a : ℝ) - 5 * t) ^ 2 * t / 180 := by
      have hb := highSocleExcessBits_le a t htop
      rwa [hmt] at hb
    have hcoef : ((b : ℝ) + e) + (c u : ℝ) ≤ B := by
      dsimp [B]
      by_cases hut : u ≤ 2 * t + 1
      · have hu3 : u ≤ 3 * t := by omega
        have hmark := mul_le_mul_of_nonneg_left
          (show (u : ℝ) ≤ 3 * (t : ℝ) by exact_mod_cast hu3) ha0
        have he : e ≤ (u : ℝ) ^ 3 / 6 + (t : ℝ) ^ 3 / 15 + 18 * (t : ℝ) ^ 2 :=
          chiefFactorEnvelope_mul_order_log_le_of_small_binary hq ht hut hqbound
        have hgap := higmanExponent_binary_heavy_log_budget_with_excess a t u ht htop hut
        rw [hmt, hmR] at hgap
        linarith only [he, hca, hmark, hgap, hbits]
      · have htu : 2 * t ≤ u := by omega
        have htuR : 2 * (t : ℝ) ≤ u := by exact_mod_cast htu
        have htR : (165 : ℝ) ≤ t := by exact_mod_cast ht
        have he : e ≤ (u : ℝ) ^ 3 / 6 + (t : ℝ) ^ 3 / 15 + 5 * (u : ℝ) ^ 2 + 8 * (t : ℝ) ^ 2 :=
          wide_core_envelope_log_le hq ht hqbound
        have hgap := higmanExponent_binary_heavy_log_budget_with_excess a t 0 ht htop (Nat.zero_le _)
        rw [hmt, hmR] at hgap
        simp only [Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, zero_add, sub_zero] at hgap
        suffices hcost : (u : ℝ) ^ 3 / 6 + 5 * (u : ℝ) ^ 2 + c u ≤
            (a : ℝ) ^ 2 * t / 5 + 2 * (a : ℝ) * t by
          nlinarith only [he, hcost, hgap, hbits, sq_nonneg (t : ℝ), mul_nonneg ha0 ht0]
        rcases le_max_iff.mp htall with hold | hroot
        · have hus := (le_max_iff.mp hold).resolve_left hut
          have hsq := Nat.le_sqrt'.mp hus
          have hcost := wide_core_action_cost_le ha0 htR hu0 huaR htuR (by exact_mod_cast hsq)
          linarith only [hca, hcost]
        · have hcube := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp hroot
          have hl : q.primeFactorsList.length ≤ t := by
            refine le_trans ?_ hst
            apply (Nat.le_log2 hq.pos.ne').mpr
            exact (two_pow_length_le_prod q.primeFactorsList
              (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq
                (Nat.prod_primeFactorsList hq.pos.ne')
          have hsqa : ((a : ℝ) - u) ^ 2 ≤ (a : ℝ) ^ 2 :=
            pow_le_pow_left₀ hasub0 (sub_le_self _ hu0) 2
          have hCard := mul_le_mul_of_nonneg_right hsqa (Nat.cast_nonneg (α := ℝ) q.primeFactors.card)
          have hLen := mul_le_mul (sub_le_self (a : ℝ) hu0)
            (show (q.primeFactorsList.length : ℝ) ≤ t by exact_mod_cast hl)
            (Nat.cast_nonneg _) ha0
          have hcp : (c u : ℝ) ≤ (a : ℝ) * u + (a : ℝ) ^ 2 * q.primeFactors.card + 2 * (a : ℝ) * t := by
            dsimp [c]
            push_cast [Nat.cast_sub hua]
            linarith only [hCard, hLen]
          by_cases h300 : 300 ≤ t
          · simp only [ite_eq_left h300] at hcube
            have hc : 8 * u ^ 3 ≤ a ^ 2 * t := by
              simpa only [Nat.mul_comm 8] using (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mp hcube
            have hk := seven_mul_card_primeFactors_le_log2_add_fifty hq
            have hdist : 6 * q.primeFactors.card ≤ t := by dsimp [s] at hst; omega
            have hprime := mul_le_mul_of_nonneg_left
              (show 6 * (q.primeFactors.card : ℝ) ≤ t by exact_mod_cast hdist) (sq_nonneg (a : ℝ))
            have hcost := cubic_core_action_cost_le_of_large_height
              (show (300 : ℝ) ≤ t by exact_mod_cast h300) hu0 huaR htuR (by exact_mod_cast hc)
            nlinarith only [hprime, hcp, hcost]
          · simp only [ite_eq_right h300] at hcube
            have hc : 32 * u ^ 3 ≤ a ^ 2 * t := by
              simpa only [Nat.mul_comm 32] using (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hcube
            have hk := seven_mul_card_primeFactors_le_log2_add_fifty hq
            have hdist : 16 * q.primeFactors.card ≤ 3 * t := by dsimp [s] at hst; omega
            have hprime := mul_le_mul_of_nonneg_left
              (show 16 * (q.primeFactors.card : ℝ) ≤ 3 * (t : ℝ) by exact_mod_cast hdist) (sq_nonneg (a : ℝ))
            have hcost := cubic_core_action_cost_le htR hu0 huaR htuR (by exact_mod_cast hc)
            nlinarith only [hprime, hcp, hcost]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc
      _ ≤ (2 : ℝ) ^ ((b : ℝ) + e) * (2 : ℝ) ^ (c u : ℝ) :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (2 : ℝ) ^ (((b : ℝ) + e) + (c u : ℝ)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcoef
  have hsize : D.card ≤ 2 ^ a := by
    change (range (min a U + 1)).card ≤ 2 ^ a
    rw [card_range]
    exact (Nat.add_le_add_right (min_le_left a U) 1).trans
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

/-- A row-dependent factor above the chief-factor envelope fits the same Higman increment. -/
theorem high_socle_excess_coefficient_le (F : ℕ → ℕ) {a q m : ℕ}
    (hq : Odd q) (hs : 165 ≤ q.log2)
    (hm : 2 ^ a * q < 2 ^ m) (hheavy : 5 * m < 7 * a)
    (hcount : ∀ n, 0 < n → F n ≤ 2 ^ highSocleExcessBits a m * (n * chiefFactorEnvelope n)) :
    ((∑ u ∈ range (min a (2 * q.log2 + 1) + 1), F (2 ^ u * q) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
  exact high_socle_excess_coefficient_le_of_cutoff F hq hs hm hheavy
    (small_core_cutoff_le_highSocleCoreCutoff hq.pos hm) hcount

end Erdos1160
