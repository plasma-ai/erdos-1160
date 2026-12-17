module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankCaps
public import Erdos1160.Hypotheses

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The capped scalar chart at upper ranks at most half the exponent
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem lowRankCappedPolynomial_le {n d k r T U : ℝ}
    (hn₀ : 0 ≤ n) (hd₀ : 0 ≤ d) (hr₀ : 0 ≤ r) (hT₀ : 0 ≤ T)
    (hd : d ≤ n / 2) (hT : T ≤ U) (hr : r ≤ d) (horder : d + k + T = n) :
    (k + T) * (d * (d + 1) / 2) + T * k + T * r * (d + k) ≤
      n ^ 3 / 16 + n ^ 2 / 8 + U * n + U * (n / 2) * n := by
  have hd₁ := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hd)
  have hd₂ := mul_nonneg hd₀ (sq_nonneg (n / 2 - d))
  have hcubic : (n - d) * d ^ 2 / 2 ≤ n ^ 3 / 16 := by
    nlinarith only [hd₁, hd₂]
  have hquadratic : (n - d) * d / 2 ≤ n ^ 2 / 8 := by
    nlinarith only [sq_nonneg (n - 2 * d)]
  have hdk : d + k ≤ n := by linarith only [hT₀, horder]
  have hk : k ≤ n := by linarith only [hd₀, hdk]
  have htk : T * k ≤ U * n :=
    (mul_le_mul_of_nonneg_left hk hT₀).trans (mul_le_mul_of_nonneg_right hT hn₀)
  have hTr : T * r ≤ U * (n / 2) :=
    (mul_le_mul_of_nonneg_right hT hr₀).trans
      (mul_le_mul_of_nonneg_left (hr.trans hd) (hT₀.trans hT))
  have haction : T * r * (d + k) ≤ U * (n / 2) * n :=
    (mul_le_mul_of_nonneg_left hdk (mul_nonneg hT₀ hr₀)).trans
      (mul_le_mul_of_nonneg_right hTr hn₀)
  rw [show k + T = n - d by linarith only [horder]]
  nlinarith only [hcubic, hquadratic, htk, haction]

private theorem lowRankCappedEnvelope_le {n : ℝ} (hn : 64 ≤ n) :
    17 * n ^ 3 / 256 + 17 * n ^ 2 / 128 ≤
      2 * n ^ 3 / 27 - 2 * n ^ 2 / 9 - 40 * n / 9 - 328 / 27 := by
  have hn₀ : 0 ≤ n := by linarith only [hn]
  have h₁ := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n)
  have h₂ := mul_nonneg (sub_nonneg.mpr hn) hn₀
  nlinarith only [h₁, h₂, hn]

private theorem lowRankCappedExponent_le_polynomial {n d k r t : ℕ} {U : ℝ}
    (hd : 2 * d ≤ n) (hT : (t : ℝ) + 1 ≤ U) (hr : r ≤ d)
    (horder : d + k + (t + 1) = n) :
    (centralElementaryThirdLayerRankCappedExponent t r d k : ℝ) ≤
      (n : ℝ) ^ 3 / 16 + (n : ℝ) ^ 2 / 8 + U * n + U * ((n : ℝ) / 2) * n := by
  have haction := Nat.mul_le_mul_right (d + k) (Nat.mul_le_mul_right r (Nat.le_succ t))
  have hraw : centralElementaryThirdLayerRankCappedExponent t r d k ≤
      (k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + (t + 1) * r * (d + k) := by
    unfold centralElementaryThirdLayerRankCappedExponent
    exact (Nat.sub_le _ _).trans (Nat.add_le_add_left haction _)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hraw
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast at hreal
  rw [Nat.cast_div_charZero hdiv] at hreal
  push_cast at hreal
  have hd' : (d : ℝ) ≤ n / 2 := by
    have h : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    linarith only [h]
  have horder' : (d : ℝ) + k + ((t : ℝ) + 1) = n := by exact_mod_cast horder
  have hr' : (r : ℝ) ≤ d := by exact_mod_cast hr
  have hbound := lowRankCappedPolynomial_le (n := n) (d := d) (k := k) (r := r)
    (T := (t : ℝ) + 1) (by positivity) (by positivity) (by positivity) (by positivity)
    hd' hT hr' horder'
  exact hreal.trans hbound

/-- At upper rank at most half the exponent, a third-layer dimension at
most one part in 128 of the exponent allows three profile indices. -/
theorem lowRankCappedExponent_le_effective {n d k r t : ℕ}
    (hn : 64 ≤ n) (hd : 2 * d ≤ n) (ht : 128 * (t + 1) ≤ n) (hr : r ≤ d)
    (horder : d + k + (t + 1) = n) :
    (centralElementaryThirdLayerRankCappedExponent t r d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (3 * (n : ℝ) + 10) := by
  have ht' : (t : ℝ) + 1 ≤ n / 128 := by
    have h : 128 * ((t : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast ht
    linarith only [h]
  have hbound := lowRankCappedExponent_le_polynomial hd ht' hr horder
  have hbudget := lowRankCappedEnvelope_le (n := n) (by exact_mod_cast hn)
  unfold higmanExponent
  push_cast
  nlinarith only [hbound, hbudget]

/-- The same low upper-rank count fits the wider dimension window
from exponent 640. -/
theorem lowRankCappedExponent_le_effective_of_wide {n d k r t : ℕ}
    (hn : 640 ≤ n) (hd : 2 * d ≤ n) (ht : 48 * (t + 1) ≤ n) (hr : r ≤ d)
    (horder : d + k + (t + 1) = n) :
    (centralElementaryThirdLayerRankCappedExponent t r d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (3 * (n : ℝ) + 10) := by
  have ht' : (t : ℝ) + 1 ≤ n / 48 := by
    have h : 48 * ((t : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast ht
    linarith only [h]
  have hbound := lowRankCappedExponent_le_polynomial hd ht' hr horder
  have hn' : (640 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n : ℝ))
  have h₂ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [hbound, h₁, h₂, hn']

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.lowRankCappedExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.lowRankCappedExponent_le_effective

/-- info: 'Erdos1160.Higman.lowRankCappedExponent_le_effective_of_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.lowRankCappedExponent_le_effective_of_wide
