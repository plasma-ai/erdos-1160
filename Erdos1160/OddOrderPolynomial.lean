module

public import Erdos1160.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial estimates for the odd-order counts

The mixed odd-order envelope uses separate logarithmic weights for the
3-part and the remaining primes. The estimates compare that envelope,
the prime-power budget, and the prime-order budget with the explicit
Higman exponent.
-/

@[expose] public section

namespace Erdos1160

/-- A rational lower bound for the base-two logarithm of three. -/
noncomputable def oddOrderLogThreeLower : ℝ := 84 / 53

/-- A rational lower bound for the base-two logarithm of five. -/
noncomputable def oddOrderLogFiveLower : ℝ := 58 / 25

/-- The lower logarithmic weight for three is strict. -/
theorem oddOrderLogThreeLower_lt_logb : oddOrderLogThreeLower < Real.logb 2 3 := by
  have hp : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ) ^ (84 : ℕ)) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num [oddOrderLogThreeLower] at *
  linarith

/-- The lower logarithmic weight for five is strict. -/
theorem oddOrderLogFiveLower_lt_logb : oddOrderLogFiveLower < Real.logb 2 5 := by
  have hp : (2 : ℝ) ^ (58 : ℕ) < (5 : ℝ) ^ (25 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ) ^ (58 : ℕ)) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num [oddOrderLogFiveLower] at *
  linarith

private noncomputable def oddThreeCoefficient : ℝ := 1 / (6 * oddOrderLogThreeLower ^ 2)

private noncomputable def oddOtherCoefficient : ℝ := 1 / (6 * oddOrderLogFiveLower ^ 2)

private noncomputable def oddOrderLeading (t : ℝ) : ℝ :=
  oddThreeCoefficient * (1 - t) ^ 3 + oddOtherCoefficient * (t ^ 3 + 9 * (1 - t) * t ^ 2)

/-- The mixed odd-order envelope, with logarithmic weights `U` and `V`. -/
noncomputable def oddOrderEnvelope (U V : ℝ) : ℝ :=
  U ^ 3 / (6 * oddOrderLogThreeLower ^ 2) +
    (V ^ 3 + 9 * U * V ^ 2) / (6 * oddOrderLogFiveLower ^ 2) + 3 / 2 * (U + V)

private theorem oddOrderLeading_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ oddOrderLeading t := by
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  unfold oddOrderLeading oddThreeCoefficient oddOtherCoefficient
  positivity

private theorem oddOrderLeading_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1 / 5) : oddOrderLeading t ≤ oddOrderLeading s := by
  have ht₀ : 0 ≤ t := hs.trans hst
  have hsum : s + t ≤ 2 / 5 := by linarith
  have hcoef : 0 ≤ 3 * oddThreeCoefficient + 9 * oddOtherCoefficient := by
    unfold oddThreeCoefficient oddOtherCoefficient
    positivity
  have hprod := mul_le_mul_of_nonneg_left hsum hcoef
  have hconst : (3 * oddThreeCoefficient + 9 * oddOtherCoefficient) * (2 / 5) ≤
      3 * oddThreeCoefficient := by
    norm_num [oddThreeCoefficient, oddOtherCoefficient, oddOrderLogThreeLower, oddOrderLogFiveLower]
  have hlinear : 0 ≤ 3 * oddThreeCoefficient -
      (3 * oddThreeCoefficient + 9 * oddOtherCoefficient) * (s + t) :=
    sub_nonneg.mpr (hprod.trans hconst)
  have hquadratic : 0 ≤ (oddThreeCoefficient + 8 * oddOtherCoefficient) *
      (s ^ 2 + s * t + t ^ 2) := by
    unfold oddThreeCoefficient oddOtherCoefficient
    positivity
  have hfactor : oddOrderLeading s - oddOrderLeading t =
      (t - s) * (3 * oddThreeCoefficient -
        (3 * oddThreeCoefficient + 9 * oddOtherCoefficient) * (s + t) +
        (oddThreeCoefficient + 8 * oddOtherCoefficient) * (s ^ 2 + s * t + t ^ 2)) := by
    unfold oddOrderLeading
    ring
  rw [← sub_nonneg, hfactor]
  exact mul_nonneg (sub_nonneg.mpr hst) (add_nonneg hlinear hquadratic)

private noncomputable def oddOrderLeadingCap : ℝ := 537 / 10000

/-- The leading cubic is bounded by a Bernstein comparison up to `3/5`
and a square decomposition above that point. -/
private theorem oddOrderLeading_le_cap {t : ℝ} (ht : 1 / 5 ≤ t) :
    oddOrderLeading t ≤ oddOrderLeadingCap := by
  rw [← sub_nonneg]
  by_cases h : t ≤ 3 / 5
  · have hleft : 0 ≤ t - 1 / 5 := sub_nonneg.mpr ht
    have hright : 0 ≤ 3 / 5 - t := sub_nonneg.mpr h
    have hgap : oddOrderLeadingCap - oddOrderLeading t =
        117529001 / 712091520 * (3 / 5 - t) ^ 3 +
        185243521 / 237363840 * (3 / 5 - t) ^ 2 * (t - 1 / 5) +
        81288281 / 237363840 * (3 / 5 - t) * (t - 1 / 5) ^ 2 +
        29310661 / 712091520 * (t - 1 / 5) ^ 3 := by
      unfold oddOrderLeadingCap oddOrderLeading oddThreeCoefficient oddOtherCoefficient
        oddOrderLogThreeLower oddOrderLogFiveLower
      ring
    rw [hgap]
    positivity
  · have hleft : 0 ≤ t - 3 / 5 := sub_nonneg.mpr (le_of_not_ge h)
    have hgap : oddOrderLeadingCap - oddOrderLeading t =
        11182369 / 35604576 * (t - 3 / 5) * (t - 7 / 10) ^ 2 +
        5355131 / 35604576 * (t - 778544377 / 1071026200) ^ 2 +
        179399018131111 / 847409638575360000 := by
      unfold oddOrderLeadingCap oddOrderLeading oddThreeCoefficient oddOtherCoefficient
        oddOrderLogThreeLower oddOrderLogFiveLower
      ring
    rw [hgap]
    positivity

private theorem oddOrderEnvelope_eq {U V : ℝ} (h : U + V ≠ 0) :
    oddOrderEnvelope U V =
      (U + V) ^ 3 * oddOrderLeading (V / (U + V)) + 3 / 2 * (U + V) := by
  unfold oddOrderEnvelope oddOrderLeading oddThreeCoefficient oddOtherCoefficient
  have hL : oddOrderLogThreeLower ≠ 0 := by norm_num [oddOrderLogThreeLower]
  have hM : oddOrderLogFiveLower ≠ 0 := by norm_num [oddOrderLogFiveLower]
  field_simp [h, hL, hM]
  ring

private theorem mixedOdds_small_ratio_lt_higman {m : ℕ} (hm : 27 ≤ m) :
    (m : ℝ) ^ 3 * oddOrderLeading (oddOrderLogFiveLower / m) + 5 / 2 * m + 10 <
      higmanExponent m := by
  have hm' : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (m : ℝ) ≠ 0 := by linarith
  have ht : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr hm'
  rw [← sub_pos]
  have hgap : higmanExponent m -
      ((m : ℝ) ^ 3 * oddOrderLeading (oddOrderLogFiveLower / m) + 5 / 2 * m + 10) =
      109 / 14112 * ((m : ℝ) - 27) ^ 3 + 226847 / 352800 * ((m : ℝ) - 27) ^ 2 +
      12720511 / 980000 * ((m : ℝ) - 27) + 16983957583 / 661500000 := by
    unfold higmanExponent oddOrderLeading oddThreeCoefficient oddOtherCoefficient
      oddOrderLogThreeLower oddOrderLogFiveLower
    field_simp [hm₀]
    ring
  rw [hgap]
  positivity

private theorem mixedOdds_large_ratio_lt_higman {m : ℕ} (hm : 27 ≤ m) :
    oddOrderLeadingCap * (m : ℝ) ^ 3 + 5 / 2 * m + 10 < higmanExponent m := by
  have hm' : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr hm'
  rw [← sub_pos]
  have hgap : higmanExponent m - (oddOrderLeadingCap * (m : ℝ) ^ 3 + 5 / 2 * m + 10) =
      5501 / 270000 * ((m : ℝ) - 27) ^ 3 + 108527 / 90000 * ((m : ℝ) - 27) ^ 2 +
      1645229 / 90000 * ((m : ℝ) - 27) + 35229 / 10000 := by
    unfold higmanExponent oddOrderLeadingCap
    ring
  rw [hgap]
  positivity

/-- The envelope for each mixed odd order leaves ten bits after allowing `2 ^ m` orders. -/
theorem oddOrderEnvelope_add_range_lt_higman {m : ℕ} (hm : 27 ≤ m) {U V : ℝ}
    (hU : 0 ≤ U) (hV : oddOrderLogFiveLower ≤ V) (hUV : U + V ≤ m) :
    oddOrderEnvelope U V + m + 10 < higmanExponent m := by
  have hM : 0 < oddOrderLogFiveLower := by norm_num [oddOrderLogFiveLower]
  have hV₀ := hM.trans_le hV
  have hS : 0 < U + V := by linarith
  have hm₀ : 0 < (m : ℝ) := hS.trans_le hUV
  set t := V / (U + V)
  have ht : 0 ≤ t := div_nonneg hV₀.le hS.le
  have ht' : t ≤ 1 := (div_le_iff₀ hS).mpr (by linarith)
  have hsmall : oddOrderLogFiveLower / m ≤ t :=
    (div_le_div_of_nonneg_left hM.le hS hUV).trans (div_le_div_of_nonneg_right hV hS.le)
  have hp := pow_le_pow_left₀ hS.le hUV 3
  have hp' : 0 ≤ (m : ℝ) ^ 3 := by positivity
  rw [oddOrderEnvelope_eq hS.ne']
  change (U + V) ^ 3 * oddOrderLeading t + 3 / 2 * (U + V) + m + 10 < higmanExponent m
  by_cases h : t ≤ 1 / 5
  · have hnonneg : 0 ≤ oddOrderLogFiveLower / m := div_nonneg hM.le hm₀.le
    have hlead := oddOrderLeading_antitone hnonneg hsmall h
    have hprod := mul_le_mul hp hlead (oddOrderLeading_nonneg ht ht') hp'
    have hgap := mixedOdds_small_ratio_lt_higman hm
    linarith
  · have hlead := oddOrderLeading_le_cap (le_of_not_ge h)
    have hprod := mul_le_mul hp hlead (oddOrderLeading_nonneg ht ht') hp'
    have hgap := mixedOdds_large_ratio_lt_higman hm
    linarith

private theorem primePower_loose_budget_lt_higman {m : ℕ} (hm : 27 ≤ m) :
    (m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2) + 2 * m + 10 < higmanExponent m := by
  have hm' : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr hm'
  rw [← sub_pos]
  have hgap : higmanExponent m -
      ((m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2) + 2 * m + 10) =
      4117 / 169344 * ((m : ℝ) - 27) ^ 3 + 86071 / 56448 * ((m : ℝ) - 27) ^ 2 +
      1546189 / 56448 * ((m : ℝ) - 27) + 592845 / 6272 := by
    unfold higmanExponent oddOrderLogThreeLower
    ring
  rw [hgap]
  positivity

/-- The composite odd prime-power budget is more than ten bits below the Higman exponent. -/
theorem oddPrimePowerBudget_lt_higman {m : ℕ} (hm : 27 ≤ m) :
    (m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2) + (m : ℝ) / 2 +
      m / oddOrderLogThreeLower + 10 < higmanExponent m := by
  have hL : (1 : ℝ) ≤ oddOrderLogThreeLower := by norm_num [oddOrderLogThreeLower]
  have hdiv := div_le_self (by positivity : 0 ≤ (m : ℝ)) hL
  linarith [primePower_loose_budget_lt_higman hm]

/-- The pure prime-power estimate fits the odd-order budget even if all
`2 ^ m` orders are used for the number of summands. -/
theorem oddPrimePower_order_bound_lt_higman {m p e : ℕ} (hm : 27 ≤ m) (hp : 3 ≤ p)
    (hpm : p ^ e ≤ 2 ^ m) :
    (e : ℝ) * (p : ℝ) ^ ((e : ℝ) ^ 3 / 8) < (2 : ℝ) ^ (higmanExponent m - m - 10) := by
  have hL : (1 : ℝ) ≤ oddOrderLogThreeLower := by norm_num [oddOrderLogThreeLower]
  have hL₀ : 0 < oddOrderLogThreeLower := zero_lt_one.trans_le hL
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hl := oddOrderLogThreeLower_lt_logb.le.trans
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hpr)
  have hpowers : (p : ℝ) ^ e ≤ (2 : ℝ) ^ m := by exact_mod_cast hpm
  have hpowers₀ : 0 < (p : ℝ) ^ e := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpowers₀ hpowers
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have he₀ : 0 ≤ (e : ℝ) := by positivity
  have heL := (mul_le_mul_of_nonneg_left hl he₀).trans hlog
  have hem : (e : ℝ) ≤ m := by
    calc
      _ = (e : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hL he₀
      _ ≤ _ := heL
  have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have heLog₀ := mul_nonneg he₀ (hL₀.le.trans hl)
  have hediv := (le_div_iff₀ hL₀).mpr heL
  have hcost : (e : ℝ) ^ 3 / 8 * Real.logb 2 p ≤
      (m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2) := by
    calc
      _ = (e : ℝ) ^ 2 / 8 * (e * Real.logb 2 p) := by ring
      _ ≤ ((m : ℝ) / oddOrderLogThreeLower) ^ 2 / 8 * m := by gcongr
      _ = _ := by field_simp [hL₀.ne']
  have hr : (p : ℝ) ^ ((e : ℝ) ^ 3 / 8) =
      (2 : ℝ) ^ ((e : ℝ) ^ 3 / 8 * Real.logb 2 p) := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hp₀]
  have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcost
  calc
    _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2)) := by
      rw [hr]
      exact mul_le_mul (hem.trans hm2) hexp (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) + (m : ℝ) ^ 3 / (8 * oddOrderLogThreeLower ^ 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by linarith [primePower_loose_budget_lt_higman hm])

/-- The prime orders and the trivial order leave more than ten bits. -/
theorem oddPrimeBudget_lt_higman {m : ℕ} (hm : 27 ≤ m) :
    (m : ℝ) + 10 < higmanExponent m := by
  have hm' : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ (m : ℝ) - 27 := sub_nonneg.mpr hm'
  rw [← sub_pos]
  have hgap : higmanExponent m - ((m : ℝ) + 10) =
      2 / 27 * ((m : ℝ) - 27) ^ 3 + 50 / 9 * ((m : ℝ) - 27) ^ 2 +
      1235 / 9 * ((m : ℝ) - 27) + 1101 := by
    unfold higmanExponent
    ring
  rw [hgap]
  positivity

end Erdos1160

/-- info: 'Erdos1160.oddOrderEnvelope_add_range_lt_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddOrderEnvelope_add_range_lt_higman

/-- info: 'Erdos1160.oddPrimePowerBudget_lt_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPrimePowerBudget_lt_higman

/-- info: 'Erdos1160.oddPrimeBudget_lt_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPrimeBudget_lt_higman

/-- info: 'Erdos1160.oddPrimePower_order_bound_lt_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPrimePower_order_bound_lt_higman
