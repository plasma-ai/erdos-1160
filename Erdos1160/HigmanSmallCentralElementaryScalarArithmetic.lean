module

public import Erdos1160.HigmanCappedLowRankEffective

import all Erdos1160.HigmanChooseThreeCast
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform effective arithmetic for the rank-capped scalar chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private noncomputable def jacobiSavingPolynomial (d r : ℝ) : ℝ :=
  r * d ^ 2 / 2 - r * (r + 2) * d / 2 + r * (r + 1) * (r + 2) / 6

private theorem cast_jacobiSavingPolynomial {d r : ℕ} (hrd : r ≤ d) :
    (↑(d.choose 3 - (d - r).choose 3 : ℕ) : ℝ) = jacobiSavingPolynomial d r := by
  rw [Nat.cast_sub (Nat.choose_le_choose 3 (Nat.sub_le _ _)),
    cast_choose_three, cast_choose_three, Nat.cast_sub hrd]
  unfold jacobiSavingPolynomial
  ring

private theorem jacobiSavingPolynomial_averaged_le {d r : ℝ}
    (hd : 3 ≤ d) (hr : 0 ≤ r) (hrd : r ≤ d) :
    r * (d - 1) * (d - 2) / 6 ≤ jacobiSavingPolynomial d r := by
  have h := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hrd))
    (show 0 ≤ 2 * d - r - 3 by linarith only [hd, hrd])
  unfold jacobiSavingPolynomial
  nlinarith only [h]

private theorem jacobiSavingPolynomial_rankTwo_sub {n d r : ℝ}
    (hn : 640 ≤ n) (hd : n / 2 ≤ d) (hr : 2 ≤ r) (hrd : r ≤ d) :
    (d - 2) ^ 2 + (r - 2) * (n ^ 2 / 48) ≤ jacobiSavingPolynomial d r := by
  have hn₀ : 0 ≤ n := by linarith only [hn]
  have h₃ : 3 * n / 8 ≤ d - 3 := by linarith only [hn, hd]
  have h₄ : 3 * n / 8 ≤ d - 4 := by linarith only [hn, hd]
  have hprod : 3 * n / 8 * (3 * n / 8) ≤ (d - 3) * (d - 4) :=
    mul_le_mul h₃ h₄ (by positivity) (by linarith only [h₃, hn₀])
  have hbase : n ^ 2 / 48 ≤ (d - 3) * (d - 4) / 6 := by
    nlinarith only [hprod, sq_nonneg n]
  have hinc := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hr)
  have havg := jacobiSavingPolynomial_averaged_le (d := d - 2) (r := r - 2)
    (by linarith only [hn, hd]) (sub_nonneg.mpr hr) (by linarith only [hrd])
  have hshift : jacobiSavingPolynomial d r =
      (d - 2) ^ 2 + jacobiSavingPolynomial (d - 2) (r - 2) := by
    unfold jacobiSavingPolynomial
    ring
  have hbound : (r - 2) * (n ^ 2 / 48) ≤ jacobiSavingPolynomial (d - 2) (r - 2) := by
    nlinarith only [hinc, havg]
  rw [hshift]
  exact add_le_add (le_refl _) hbound

private theorem rankTwoBase_le {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) - (d - 2) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 145 * n / 24 - 4 / 3 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have h₃ := sq_nonneg (u - 4 / 3)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

private theorem highRankCappedPolynomial_le {n d T r : ℝ}
    (hn : 640 ≤ n) (hd : n / 2 ≤ d) (hdt : d + T ≤ n)
    (hT : 5 ≤ T) (hTn : T ≤ n / 48) (hr : 2 ≤ r) (hrd : r ≤ d) :
    (n - d) * (d * (d + 1) / 2) + T * (n - d - T) + (T - 1) * r * (n - T) -
      jacobiSavingPolynomial d r ≤
      2 * n ^ 3 / 27 - 2 * n ^ 2 / 9 - 40 * n / 9 - 328 / 27 := by
  have hn₀ : 0 ≤ n := by linarith only [hn]
  have hd₀ : 0 ≤ d := by linarith only [hn, hd]
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hk₀ : 0 ≤ n - d - T := by linarith only [hdt]
  have hTk : T * (n - d - T) ≤ n ^ 2 / 48 := by
    have h := mul_le_mul hTn (show n - d - T ≤ n by linarith only [hd₀, hT₀])
      hk₀ (by positivity : 0 ≤ n / 48)
    nlinarith only [h]
  have hcharge : (T - 1) * (n - T) ≤ n ^ 2 / 48 := by
    have h := mul_le_mul (show T - 1 ≤ n / 48 by linarith only [hTn])
      (show n - T ≤ n by linarith only [hT]) (by linarith only [hdt, hd₀] : 0 ≤ n - T)
      (by positivity : 0 ≤ n / 48)
    nlinarith only [h]
  have haction := mul_le_mul_of_nonneg_right hcharge (show 0 ≤ r by linarith only [hr])
  have hsave := jacobiSavingPolynomial_rankTwo_sub hn hd hr hrd
  have hbase := rankTwoBase_le hn₀ hd₀
  have hmargin := mul_nonneg hn₀ (sub_nonneg.mpr hn)
  nlinarith only [hTk, haction, hsave, hbase, hn, hmargin]

/-- Each allowed upper rank, third-layer dimension and scalar rank pays
for three profile indices in the effective count. -/
theorem wideCentralElementaryRankCappedExponent_le_effective {n d k t r : ℕ}
    (hn : 640 ≤ n) (hT : 5 ≤ t + 1) (hTn : 48 * (t + 1) ≤ n) (hr : 2 ≤ r)
    (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + (t + 1) = n) :
    (centralElementaryThirdLayerRankCappedExponent t r d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (3 * (n : ℝ) + 10) := by
  by_cases hd : 2 * d ≤ n
  · exact lowRankCappedExponent_le_effective_of_wide hn hd hTn hrd hdk
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs₁ : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + t * r * (d + k) := by
    rw [Nat.add_mul]
    omega
  unfold centralElementaryThirdLayerRankCappedExponent
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, cast_jacobiSavingPolynomial hrd]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - ((t : ℝ) + 1) := by
    have h : (d : ℝ) + k + ((t : ℝ) + 1) = n := by exact_mod_cast hdk
    linarith only [h]
  rw [hk']
  have hd' : (n : ℝ) / 2 ≤ d := by
    have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show n ≤ 2 * d by omega)
    linarith only [h]
  have hdt : (d : ℝ) + ((t : ℝ) + 1) ≤ n := by
    exact_mod_cast (show d + (t + 1) ≤ n by omega)
  have hTn' : (t : ℝ) + 1 ≤ (n : ℝ) / 48 := by
    have h : (48 : ℝ) * ((t : ℝ) + 1) ≤ n := by exact_mod_cast hTn
    linarith only [h]
  have h := highRankCappedPolynomial_le (n := n) (d := d) (T := (t : ℝ) + 1) (r := r)
    (by exact_mod_cast hn) hd' hdt (by exact_mod_cast hT) hTn'
    (by exact_mod_cast hr) (by exact_mod_cast hrd)
  unfold higmanExponent
  push_cast
  nlinarith only [h]

/-- The narrower dimension window implies the same effective exponent bound. -/
theorem smallCentralElementaryRankCappedExponent_le_effective {n d k t r : ℕ}
    (hT : 5 ≤ t + 1) (hTn : 128 * (t + 1) ≤ n) (hr : 2 ≤ r)
    (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + (t + 1) = n) :
    (centralElementaryThirdLayerRankCappedExponent t r d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (3 * (n : ℝ) + 10) :=
  wideCentralElementaryRankCappedExponent_le_effective (by omega) hT (by omega) hr hrd hrk hdk

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.smallCentralElementaryRankCappedExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.smallCentralElementaryRankCappedExponent_le_effective

/-- info: 'Erdos1160.Higman.wideCentralElementaryRankCappedExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.wideCentralElementaryRankCappedExponent_le_effective
