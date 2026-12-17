module

public import Erdos1160.Hypotheses
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponent budget for central first layers
-/

@[expose] public section

namespace Erdos1160

/-- A central first layer of order `2 ^ t` and its next layer of order
`2 ^ s`, with `s ≥ 2`, leaves room for both kernel types and profiles. -/
theorem central_profile_exponent_le {n d t s : ℕ} (hn : 172 ≤ n)
    (hdt : d + t = n) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    ((d * t + d.choose 2 * (t - s) + t * (t + 1) / 2 + 2 * n + 2 : ℕ) : ℝ) ≤
      higmanExponent (n + 1) - n := by
  have hnr : (172 : ℝ) ≤ n := by exact_mod_cast hn
  have hdtr : (d : ℝ) + t = n := by exact_mod_cast hdt
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hchoose : (d.choose 2 : ℝ) ≤ d * ((d : ℝ) - 1) / 2 := by
    obtain rfl | hdn := Nat.eq_zero_or_pos d
    · norm_num
    have hchooseNat := Nat.div_mul_le_self (d * (d - 1)) 2
    rw [← Nat.choose_two_right] at hchooseNat
    have hchooseCast : ((d.choose 2 * 2 : ℕ) : ℝ) ≤ (d * (d - 1) : ℕ) := by
      exact_mod_cast hchooseNat
    push_cast [Nat.cast_sub hdn] at hchooseCast
    linarith only [hchooseCast]
  have hdiffNat : t - s ≤ t - 2 := Nat.sub_le_sub_left hs t
  have hdiff : (↑(t - s) : ℝ) ≤ (t : ℝ) - 2 := by
    have hc : (↑(t - s) : ℝ) ≤ (↑(t - 2) : ℝ) := by exact_mod_cast hdiffNat
    rwa [Nat.cast_sub ht, Nat.cast_ofNat] at hc
  have hcoeff := mul_le_mul hchoose hdiff (show 0 ≤ (↑(t - s) : ℝ) by positivity)
    ((by positivity : 0 ≤ (d.choose 2 : ℝ)).trans hchoose)
  have hpartNat := Nat.div_mul_le_self (t * (t + 1)) 2
  have hpartCast : ((t * (t + 1) / 2 * 2 : ℕ) : ℝ) ≤ (t * (t + 1) : ℕ) := by
    exact_mod_cast hpartNat
  push_cast at hpartCast
  set u : ℝ := 2 * (n : ℝ) - 3 * d with hu
  have hcubic : (d : ℝ) ^ 2 * t / 2 + (n : ℝ) * u ^ 2 / 54 ≤
      2 / 27 * (n : ℝ) ^ 3 := by
    rw [hu, ← hdtr]
    nlinarith only [mul_nonneg (sq_nonneg (2 * ((d : ℝ) + t) - 3 * d)) hd0]
  have hquad : (t : ℝ) * n / 2 - (d : ℝ) ^ 2 =
      -5 / 18 * (n : ℝ) ^ 2 + 11 * n * u / 18 - u ^ 2 / 9 := by
    rw [hu, ← hdtr]
    ring
  have hsq := mul_nonneg hn0 (sq_nonneg (u - 33 / 2))
  have hnquad := mul_le_mul_of_nonneg_right hnr hn0
  unfold higmanExponent
  push_cast
  nlinarith only [hcoeff, hpartCast, hcubic, hquad, hsq, sq_nonneg u, hnquad, hnr, hdtr, ht0,
    congrArg (fun x : ℝ => x * t) hdtr]

/-- A product enumeration of abelian kernel types fits the quadratic budget. -/
theorem central_abelian_product_bound_le {t : ℕ} (ht : 6 ≤ t) :
    (t + 1) ^ (t + 1) ≤ 2 ^ (t * (t + 1) / 2) := by
  have htwo : ∀ q : ℕ, 3 ≤ q → 2 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = r + 3 := ⟨q - 3, by omega⟩
    induction r with
    | zero => decide
    | succ r ih =>
      rw [Nat.succ_add, pow_succ']
      have h := Nat.mul_le_mul_left 2 (ih (by omega))
      omega
  have hbase : t + 1 ≤ 2 ^ (t / 2) := by
    exact (by omega : t + 1 ≤ 2 * (t / 2 + 1)).trans (htwo (t / 2) (by omega))
  have hExp : t / 2 * (t + 1) ≤ t * (t + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have h := Nat.mul_le_mul_right (t + 1) (Nat.div_mul_le_self t 2)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  calc
    (t + 1) ^ (t + 1) ≤ (2 ^ (t / 2)) ^ (t + 1) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (t / 2 * (t + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (t * (t + 1) / 2) := Nat.pow_le_pow_right (by decide) hExp

/-- A product enumeration of abelian kernel types fits the quadratic budget
with two additional bits for the small orders. -/
theorem central_abelian_product_bound_uniform_le (t : ℕ) :
    (t + 1) ^ (t + 1) ≤ 2 ^ (t * (t + 1) / 2 + 2) := by
  by_cases ht : 6 ≤ t
  · exact (central_abelian_product_bound_le ht).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · interval_cases t <;> decide

end Erdos1160

/-- info: 'Erdos1160.central_profile_exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_profile_exponent_le

/-- info: 'Erdos1160.central_abelian_product_bound_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_abelian_product_bound_le
/-- info: 'Erdos1160.central_abelian_product_bound_uniform_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_abelian_product_bound_uniform_le
