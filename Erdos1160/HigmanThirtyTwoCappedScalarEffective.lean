module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankCaps
public import Erdos1160.Hypotheses

import all Erdos1160.HigmanChooseThreeCast
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective bounds for capped scalar ranks in the elementary third layer of order 32
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem cast_rankCapped_jacobi_saving {d r : ℕ} (hrd : r ≤ d) :
    (↑(d.choose 3 - (d - r).choose 3 : ℕ) : ℝ) =
      (r : ℝ) / 2 * (d : ℝ) ^ 2 - (r : ℝ) * ((r : ℝ) + 2) / 2 * d +
        (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) / 6 := by
  rw [Nat.cast_sub (Nat.choose_le_choose 3 (Nat.sub_le _ _)),
    cast_choose_three, cast_choose_three, Nat.cast_sub hrd]
  ring

private theorem rankCapped_polynomial_le {n d : ℝ} {r : ℕ} (hn : 256 ≤ n) (hd : 0 ≤ d)
    (hr₀ : 2 ≤ r) (hr₁ : r ≤ 6) :
    (n - d) * (d * (d + 1) / 2) + 5 * (n - d - 5) + 4 * (r : ℝ) * (n - 5) -
      ((r : ℝ) / 2 * d ^ 2 - (r : ℝ) * ((r : ℝ) + 2) / 2 * d +
        (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) / 6) ≤
      2 * n ^ 3 / 27 - 2 * n ^ 2 / 9 - 31 * n / 9 - 328 / 27 := by
  let u := d - 2 * n / 3
  have hn₀ : 0 ≤ n := by linarith only [hn]
  have ha := mul_nonneg hd (sq_nonneg u)
  have hb := mul_nonneg hn₀ (sq_nonneg (u + (1 + 4 * (r : ℝ)) / 2))
  have hc := sq_nonneg (u - (((r : ℝ) * ((r : ℝ) + 2) / 2 - 5) / ((r : ℝ) + 1)))
  have hnmargin := mul_nonneg (sub_nonneg.mpr hn) hn₀
  dsimp only [u] at ha hb hc
  interval_cases r <;>
    norm_num at hb hc ⊢ <;>
    nlinarith only [ha, hb, hc, hn, hnmargin]

/-- Capped actions at scalar ranks two through six pay for both profile
indices and one part in 1024 of the effective count scale. -/
theorem thirtyTwoRankCappedExponent_le_effective {n d k r : ℕ}
    (hn : 256 ≤ n) (hr₀ : 2 ≤ r) (hr₁ : r ≤ 6)
    (hrd : r ≤ d) (hrk : r ≤ k) (hdk : d + k + 5 = n) :
    (centralElementaryThirdLayerRankCappedExponent 4 r d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hrd hrk
  have hs₁ : d.choose 3 - (d - r).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + (4 + 1)) * (d * (d + 1) / 2) + (4 + 1) * k + 4 * r * (d + k) := by
    rw [Nat.add_mul]
    omega
  unfold centralElementaryThirdLayerRankCappedExponent
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, cast_rankCapped_jacobi_saving hrd]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - 5 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  rw [hk']
  have h := rankCapped_polynomial_le (n := n) (d := d) (by exact_mod_cast hn)
    (by positivity) hr₀ hr₁
  unfold higmanExponent
  push_cast
  nlinarith only [h]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoRankCappedExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoRankCappedExponent_le_effective
