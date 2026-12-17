module

public import Erdos1160.Hypotheses

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem full_action_quadratic_saving {n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 24 * (n - d - 3) + 2 - (d - 7) ^ 2 ≤
      2 * n ^ 3 / 27 - n ^ 2 / 3 + 497 * n / 24 - 307 / 3 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 9 / 2))
  have h₃ := sq_nonneg (u + 10 / 3)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- The full-action order-eight chart exponent fits the effective tail
with room for four finite indices. -/
theorem raw_noncentral_eight_full_action_exponent_le_effective {n d k : ℕ}
    (hn : 256 ≤ n) (hdk : d + k + 3 = n) :
    (↑((k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 : ℕ) : ℝ) +
      (4 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n := by
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  have hsub : (d - 7) ^ 2 ≤ (k + 3) * (d * (d + 1) / 2) + 24 * k + 2 := by
    calc
      _ ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
      _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (d * (d + 1) / 2) := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
      _ ≤ (k + 3) * (d * (d + 1) / 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  have hk : (k : ℝ) = (n : ℝ) - d - 3 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith
  rw [Nat.cast_sub hsub]
  push_cast
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  by_cases hd : 7 ≤ d
  · rw [Nat.cast_sub hd]
    push_cast
    rw [hk]
    have h := full_action_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
      (show (0 : ℝ) ≤ d by positivity)
    unfold higmanExponent
    push_cast
    nlinarith only [h, hn', hn₂]
  · have hd₆ : (d : ℝ) ≤ 6 := by exact_mod_cast (show d ≤ 6 by omega)
    have hd₀ : 0 ≤ (d : ℝ) := by positivity
    have hD : (d : ℝ) * (d + 1) / 2 ≤ 21 := by
      have h := mul_le_mul hd₆ (show (d : ℝ) + 1 ≤ 7 by linarith) (by positivity) (by norm_num)
      linarith
    have hprod := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ k + 3 by positivity)
    rw [show d - 7 = 0 by omega]
    norm_num
    have hcube := mul_nonneg (show (0 : ℝ) ≤ n - 17 by linarith) (sq_nonneg (n : ℝ))
    unfold higmanExponent
    push_cast
    nlinarith only [hprod, hk, hd₀, hn', hn₂, hcube]

/-- Two determined bottom bits per strict pair in the conjugation kernel
pay for the abelian second-layer chart. -/
theorem noncentral_eight_full_action_abelian_raw_le {d k : ℕ} :
    (k + 3) * (d * (d + 1) / 2) + 9 * k + 2 - 2 * (d - 2).choose 2 ≤
      (k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 := by
  let t := d - 2
  have hdiv : 2 ∣ t * (t - 1) := by
    rcases t with _ | t
    · simp
    · rw [Nat.add_sub_cancel, Nat.mul_comm]
      exact Nat.two_dvd_mul_add_one t
  have he : 2 * (d - 2).choose 2 = (d - 2) * (d - 3) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel hdiv]
    congr 1
  have hs : (d - 7) ^ 2 ≤ 2 * (d - 2).choose 2 := by
    rw [he, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Each rank of the lower alternating form removes one coordinate from
all upper relators in the centralizer of the third layer. -/
theorem noncentral_eight_full_action_nonabelian_raw_le {d k r : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) :
    (k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * r) -
        r * ((d - 2) * (d - 1) / 2) ≤
      (k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 := by
  by_cases hd : 7 ≤ d
  · let t := d - 2
    let D := (d - 2) * (d - 1) / 2
    let Q := 3 * t
    have hD : 2 * D = t * (t + 1) := by
      dsimp [D, t]
      rw [show d - 1 = d - 2 + 1 by omega, Nat.mul_comm 2,
        Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (d - 2))]
    have hpair : (d - 7) ^ 2 + 2 * Q ≤ 2 * D := by
      have ht : 5 ≤ t := by dsimp [t]; omega
      rw [hD, show d - 7 = t - 5 by dsimp [t]; omega]
      have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
      have hcast : (↑(t - 5 : ℕ) : ℝ) ^ 2 + 2 * (3 * (t : ℝ)) ≤ (t : ℝ) * (t + 1) := by
        rw [Nat.cast_sub ht]
        push_cast
        nlinarith only [ht']
      dsimp only [Q]
      exact_mod_cast hcast
    have hQ : Q ≤ D := by omega
    have hS : (d - 7) ^ 2 + r * Q ≤ r * D := by
      have h := Nat.mul_le_mul_right (D - Q) hr
      have hD' : D - Q + Q = D := Nat.sub_add_cancel hQ
      have hrD : r * (D - Q) + r * Q = r * D := by rw [← Nat.mul_add, hD']
      omega
    have hcost : 3 * (2 * k + (d - 2) * r) = 6 * k + r * Q := by
      dsimp [Q, t]
      ring
    rw [hcost]
    change _ - r * D ≤ _
    omega
  · have hd₆ : d - 2 ≤ 4 := by omega
    have hd₀ : d - 7 = 0 := by omega
    have hdk : (d - 2) * r ≤ 4 * k := Nat.mul_le_mul hd₆ hrk
    rw [hd₀, zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.sub_zero]
    omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.raw_noncentral_eight_full_action_exponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.raw_noncentral_eight_full_action_exponent_le_effective

/-- info: 'Erdos1160.Higman.noncentral_eight_full_action_abelian_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentral_eight_full_action_abelian_raw_le

/-- info: 'Erdos1160.Higman.noncentral_eight_full_action_nonabelian_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentral_eight_full_action_nonabelian_raw_le
