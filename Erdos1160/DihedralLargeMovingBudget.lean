module

public import Erdos1160.HigmanClassTwoEffective
public import Erdos1160.HigmanNormalCyclicFourLower

import Erdos1160.HigmanGeometricCardinality
import Erdos1160.PrimeGroupCode
import Erdos1160.TwoGroupExtremeRanks
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The budget for dihedral displacement profiles of large moving rank
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The weight for fixed subgroup exponent `h`, moving rank `2 * x`, and
displacement Frattini exponent `w`. -/
noncomputable def dihedralLargeMovingProfileWeight (h x w : ℕ) : ℕ :=
  (2 ^ (h + 1) - 1) * g (2 ^ (h + 1)) * 2 ^ (w * x ^ 2) *
    gaussProduct (2 * x) x * 2 ^ (w * h)

/-- Sum the dihedral weights over the moving dimensions `2 * x` with
`n ≤ (r + 1) * x`. The fixed subgroup has order `2 ^ (n - 2 * x)`. -/
noncomputable def dihedralMovingProfileSum (r n : ℕ) : ℕ :=
  ∑ x ∈ Icc ((n + r) / (r + 1)) (n / 2),
    ∑ w ∈ range (n - 2 * x + 1), dihedralLargeMovingProfileWeight (n - 2 * x) x w

/-- The dihedral weights for moving rank at least one third of the core exponent. -/
noncomputable def dihedralLargeMovingProfileSum (n : ℕ) : ℕ := dihedralMovingProfileSum 5 n

/-- The fixed-subgroup, displacement, and gluing weight in the normal
Sylow-two case. -/
noncomputable def normalTwoLargeMovingProfileWeight (h x w : ℕ) : ℕ :=
  g (2 ^ h) * 2 ^ (w * x ^ 2) * 2 ^ (w * h)

/-- Sum the normal Sylow-two weights over the moving dimensions `2 * x`
with `n ≤ (r + 1) * x`. -/
noncomputable def normalTwoMovingProfileSum (r n : ℕ) : ℕ :=
  ∑ x ∈ Icc ((n + r) / (r + 1)) (n / 2),
    ∑ w ∈ range (n - 2 * x + 1), normalTwoLargeMovingProfileWeight (n - 2 * x) x w

/-- The normal Sylow-two weights for moving rank at least one third of the
binary order exponent. -/
noncomputable def normalTwoLargeMovingProfileSum (n : ℕ) : ℕ := normalTwoMovingProfileSum 5 n

private theorem cast_choose_three_add_two (h : ℕ) :
    ((h + 2).choose 3 : ℝ) = (h : ℝ) ^ 3 / 6 + (h : ℝ) ^ 2 / 2 + (h : ℝ) / 3 := by
  have hnat : 6 * (h + 2).choose 3 = h * ((h + 1) * (h + 2)) := by
    calc
      _ = (h + 2).descFactorial 3 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
      _ = _ := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
        congr 2
  have hreal : 6 * ((h + 2).choose 3 : ℝ) = (h : ℝ) * (((h : ℝ) + 1) * ((h : ℝ) + 2)) := by
    exact_mod_cast hnat
  linarith only [hreal]

private theorem profile_weight_le_power {h x w b : ℕ} (hw : w ≤ h)
    (hg : g (2 ^ (h + 1)) ≤ 2 ^ b) :
    dihedralLargeMovingProfileWeight h x w ≤
      2 ^ (b + h * x ^ 2 + x ^ 2 + h * h + h + 3) := by
  have hs := gaussCard_le_four_pow (2 * x) x
  rw [← gaussProduct_eq_gaussCard, show 2 * x - x = x by omega] at hs
  have hx : 2 ^ (w * x ^ 2) ≤ (2 : ℕ) ^ (h * x ^ 2) :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ hw)
  have hh : 2 ^ (w * h) ≤ (2 : ℕ) ^ (h * h) :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ hw)
  unfold dihedralLargeMovingProfileWeight
  calc
    _ ≤ 2 ^ (h + 1) * 2 ^ b * 2 ^ (h * x ^ 2) *
          (4 * 2 ^ (x * x)) * 2 ^ (h * h) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) hg) hx) hs) hh
    _ = _ := by simp only [pow_add]; ring

private noncomputable def largeMovingExponent (n : ℕ) : ℝ :=
  (11 / 162 : ℝ) * (n : ℝ) ^ 3 + (25 / 36 : ℝ) * (n : ℝ) ^ 2 + (8 / 9 : ℝ) * n + 3

/-- The cubic contribution attains its largest value at fixed dimension
`2 * n / 3` on the large-moving-rank range. -/
private theorem large_moving_cubic_le {n h x : ℝ} (hfix : 3 * h ≤ 2 * n)
    (htotal : h + 2 * x = n) : h * x ^ 2 + h ^ 3 / 6 ≤ (11 / 162 : ℝ) * n ^ 3 := by
  have hgap : 0 ≤ 2 * n / 3 - h := by linarith only [hfix]
  have hfac : 0 ≤ (5 / 12 : ℝ) * (h - 4 * n / 15) ^ 2 + (13 / 180 : ℝ) * n ^ 2 := by
    positivity
  have hprod := mul_nonneg hgap hfac
  have hx : x = (n - h) / 2 := by linarith only [htotal]
  rw [hx]
  nlinarith only [hprod]

private theorem large_moving_quadratic_le {n h x : ℝ} (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hfix : 3 * h ≤ 2 * n) (htotal : h + 2 * x = n) :
    x ^ 2 + 3 * h ^ 2 / 2 ≤ (25 / 36 : ℝ) * n ^ 2 := by
  have hgap : 0 ≤ 2 * n / 3 - h := by linarith only [hfix]
  have hhgap := mul_nonneg hh hgap
  have hngap := mul_nonneg hn hgap
  have hx : x = (n - h) / 2 := by linarith only [htotal]
  rw [hx]
  nlinarith only [hhgap, hngap]

private theorem profile_weight_real_le {n h x w : ℕ} (hn : h + 2 * x = n)
    (hx : n ≤ 6 * x) (hw : w ≤ h) :
    (dihedralLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ largeMovingExponent n := by
  have htotal : (h : ℝ) + 2 * (x : ℝ) = (n : ℝ) := by exact_mod_cast hn
  have hfix : 3 * (h : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show 3 * h ≤ 2 * n by omega)
  have hc := large_moving_cubic_le hfix htotal
  have hq := large_moving_quadratic_le (Nat.cast_nonneg n) (Nat.cast_nonneg h) hfix htotal
  have he : (((h + 2).choose 3 + h * x ^ 2 + x ^ 2 + h * h + h + 3 : ℕ) : ℝ) ≤
      largeMovingExponent n := by
    unfold largeMovingExponent
    push_cast
    rw [cast_choose_three_add_two]
    linarith only [hc, hq, hfix]
  calc
    _ ≤ (2 : ℝ) ^ ((h + 2).choose 3 + h * x ^ 2 + x ^ 2 + h * h + h + 3) := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact_mod_cast profile_weight_le_power (x := x) hw (PrimePresentation.g_prime_pow_le (p := 2))
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

private theorem profile_count_le_power (n : ℕ) (hn : 8 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : (8 : ℤ) ≤ n := by exact_mod_cast hn
    have hstep : (n + 2) ^ 2 ≤ 2 * (n + 1) ^ 2 := by
      exact_mod_cast (show ((n : ℤ) + 2) ^ 2 ≤ 2 * ((n : ℤ) + 1) ^ 2 by
        nlinarith only [h, sq_nonneg ((n : ℤ) - 8)])
    calc
      _ ≤ 2 * (n + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

private theorem large_moving_exponent_budget {n : ℕ} (hn : 82 ≤ n) :
    (n : ℝ) + 7 + largeMovingExponent n ≤ higmanExponent (n + 3) := by
  have hnR : (82 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sq_nonneg ((n : ℝ) - 82)
  have hc := mul_nonneg (sub_nonneg.mpr hnR) hs
  unfold largeMovingExponent higmanExponent
  push_cast only [Nat.cast_add, Nat.cast_ofNat]
  nlinarith only [hnR, hs, hc]

private theorem moving_profile_budget {n m r : ℕ} (hn : 8 ≤ n) (hm : 7 ≤ m)
    (W : ℕ → ℕ → ℕ) (L : ℝ)
    (hweight : ∀ x ∈ Icc ((n + r) / (r + 1)) (n / 2), ∀ w ∈ range (n - 2 * x + 1),
      (W x w : ℝ) ≤ (2 : ℝ) ^ L)
    (hcost : (n : ℝ) + 7 + L ≤ higmanExponent m) :
    128 * (∑ x ∈ Icc ((n + r) / (r + 1)) (n / 2), ∑ w ∈ range (n - 2 * x + 1), W x w) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m) := by
  let B := (2 : ℝ) ^ L
  let P := (n : ℝ) + 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcard : (#(Icc ((n + r) / (r + 1)) (n / 2)) : ℝ) ≤ P := by
    dsimp only [P]
    exact_mod_cast (show #(Icc ((n + r) / (r + 1)) (n / 2)) ≤ n + 1 by
      rw [Nat.card_Icc]
      exact (Nat.sub_le _ _).trans (by omega))
  have hrow (x : ℕ) (hx : x ∈ Icc ((n + r) / (r + 1)) (n / 2)) :
      (∑ w ∈ range (n - 2 * x + 1), (W x w : ℝ))
        ≤ P * B := by
    have hcnt : ((n - 2 * x + 1 : ℕ) : ℝ) ≤ P := by
      dsimp only [P]
      exact_mod_cast (show n - 2 * x + 1 ≤ n + 1 by omega)
    calc
      _ ≤ ∑ _w ∈ range (n - 2 * x + 1), B := sum_le_sum (hweight x hx)
      _ = ((n - 2 * x + 1 : ℕ) : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcnt hB
  let S := ∑ x ∈ Icc ((n + r) / (r + 1)) (n / 2), ∑ w ∈ range (n - 2 * x + 1), W x w
  have hsum : (S : ℝ) ≤ P ^ 2 * B := by
    dsimp only [S]
    push_cast only [Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ Icc ((n + r) / (r + 1)) (n / 2), P * B := sum_le_sum hrow
      _ = (#(Icc ((n + r) / (r + 1)) (n / 2)) : ℝ) * (P * B) := by simp
      _ ≤ P * (P * B) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hP hB)
      _ = _ := by ring
  have hpref : P ^ 2 ≤ (2 : ℝ) ^ n := by
    dsimp only [P]
    exact_mod_cast profile_count_le_power n hn
  have hbudget : (128 : ℝ) * S ≤ (2 : ℝ) ^ higmanExponent m := by
    calc
      _ ≤ 128 * (P ^ 2 * B) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 128 * ((2 : ℝ) ^ n * B) := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) + 7 + L) := by
        dsimp only [B]
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        norm_num [Real.rpow_natCast]
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost
  exact_mod_cast hbudget.trans (higman_lower_bound_outside_normal_cyclic_four hm)

/-- The large-moving-rank profiles use at most one part in 128 of the
binary groups outside the normal cyclic order-four replacement. -/
theorem dihedral_large_moving_profile_budget {n : ℕ} (hn : 82 ≤ n) :
    128 * dihedralLargeMovingProfileSum n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) := by
  apply moving_profile_budget (r := 5) (by omega) (by omega) _ (largeMovingExponent n) _
    (large_moving_exponent_budget hn)
  intro x hx w hw
  obtain ⟨hlower, hupper⟩ := mem_Icc.mp hx
  exact profile_weight_real_le (by omega) (by omega) (by have := mem_range.mp hw; omega)

private theorem cast_choose_three_add_one_le (h : ℕ) :
    ((h + 1).choose 3 : ℝ) ≤ (h : ℝ) ^ 3 / 6 := by
  cases h with
  | zero => norm_num [Nat.choose]
  | succ h =>
    have hc := cast_choose_three_add_two h
    change ((h + 2).choose 3 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) ^ 3 / 6
    push_cast
    linarith only [hc, Nat.cast_nonneg (α := ℝ) h]

private noncomputable def normalTwoMovingExponent (n : ℕ) : ℝ :=
  (11 / 162 : ℝ) * (n : ℝ) ^ 3 + (4 / 9 : ℝ) * (n : ℝ) ^ 2

private theorem normal_two_profile_weight_le_power {h x w b : ℕ} (hw : w ≤ h)
    (hg : g (2 ^ h) ≤ 2 ^ b) :
    normalTwoLargeMovingProfileWeight h x w ≤ 2 ^ (b + h * x ^ 2 + h * h) := by
  have hx : 2 ^ (w * x ^ 2) ≤ (2 : ℕ) ^ (h * x ^ 2) :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ hw)
  have hh : 2 ^ (w * h) ≤ (2 : ℕ) ^ (h * h) :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ hw)
  unfold normalTwoLargeMovingProfileWeight
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hg hx) hh

private theorem normal_two_profile_weight_real_le {n h x w : ℕ} (hn : h + 2 * x = n)
    (hx : n ≤ 6 * x) (hw : w ≤ h) :
    (normalTwoLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ normalTwoMovingExponent n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hraw := normal_two_profile_weight_le_power (x := x) hw
    (PrimePresentation.g_prime_pow_le (p := 2) (n := h))
  have htotal : (h : ℝ) + 2 * (x : ℝ) = (n : ℝ) := by exact_mod_cast hn
  have hfix : 3 * (h : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show 3 * h ≤ 2 * n by omega)
  have hs : (h : ℝ) ≤ 2 * (n : ℝ) / 3 := by linarith only [hfix]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) h) hs 2
  have hc := large_moving_cubic_le hfix htotal
  have he : (((h + 1).choose 3 + h * x ^ 2 + h * h : ℕ) : ℝ) ≤ normalTwoMovingExponent n := by
    unfold normalTwoMovingExponent
    push_cast
    linarith only [cast_choose_three_add_one_le h, hc, hsq]
  have hraw' : (normalTwoLargeMovingProfileWeight h x w : ℝ) ≤
      (2 : ℝ) ^ ((h + 1).choose 3 + h * x ^ 2 + h * h) := by exact_mod_cast hraw
  rw [← Real.rpow_natCast] at hraw'
  exact hraw'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

/-- From exponent 76, the large-moving-rank profiles in the normal
Sylow-two case fit the restricted binary budget. -/
theorem normal_two_large_moving_profile_budget {n : ℕ} (hn : 76 ≤ n) :
    128 * normalTwoLargeMovingProfileSum n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 2)) := by
  apply moving_profile_budget (r := 5) (by omega) (by omega) _ (normalTwoMovingExponent n)
  · intro x hx w hw
    obtain ⟨hlower, hupper⟩ := mem_Icc.mp hx
    exact normal_two_profile_weight_real_le (by omega) (by omega)
      (by have := mem_range.mp hw; omega)
  · have hnR : (76 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := sq_nonneg ((n : ℝ) - 76)
    have hc := mul_nonneg (sub_nonneg.mpr hnR) hs
    unfold normalTwoMovingExponent higmanExponent
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hnR, hs, hc]

private theorem fifth_moving_cubic_le {n h x : ℝ} (hfix : 5 * h ≤ 4 * n)
    (htotal : h + 2 * x = n) : h * x ^ 2 + h ^ 3 / 8 ≤ (9 / 125 : ℝ) * n ^ 3 := by
  have hgap : 0 ≤ 4 * n / 5 - h := by linarith only [hfix]
  have hfac : 0 ≤ (3 / 8 : ℝ) * (h - 4 * n / 15) ^ 2 + (19 / 300 : ℝ) * n ^ 2 := by
    positivity
  have hprod := mul_nonneg hgap hfac
  have hx : x = (n - h) / 2 := by linarith only [htotal]
  rw [hx]
  nlinarith only [hprod]

private theorem fifth_moving_quadratic_le {n h x : ℝ} (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hfix : 5 * h ≤ 4 * n) (htotal : h + 2 * x = n) :
    x ^ 2 + 11 * h ^ 2 / 8 ≤ (89 / 100 : ℝ) * n ^ 2 := by
  have hgap : 0 ≤ 4 * n / 5 - h := by linarith only [hfix]
  have hhgap := mul_nonneg hh hgap
  have hngap := mul_nonneg hn hgap
  have hx : x = (n - h) / 2 := by linarith only [htotal]
  rw [hx]
  nlinarith only [hhgap, hngap]

private theorem cast_cube_div_eight_le (h : ℕ) :
    ((h ^ 3 / 8 : ℕ) : ℝ) ≤ (h : ℝ) ^ 3 / 8 := by
  have hc : ((h ^ 3 / 8 : ℕ) : ℝ) * 8 ≤ (h : ℝ) ^ 3 := by
    exact_mod_cast Nat.div_mul_le_self (h ^ 3) 8
  linarith only [hc]

private noncomputable def dihedralFifthMovingExponent (n : ℕ) : ℝ :=
  (9 / 125 : ℝ) * (n : ℝ) ^ 3 + (89 / 100 : ℝ) * (n : ℝ) ^ 2 + (7 / 2 : ℝ) * n + 49 / 8

private theorem dihedral_fifth_moving_profile_weight_real_le {n h x w : ℕ} (hn : h + 2 * x = n)
    (hx : n ≤ 10 * x) (hw : w ≤ h) :
    (dihedralLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ dihedralFifthMovingExponent n := by
  have hraw := profile_weight_le_power (x := x) hw (g_two_pow_le_rank_cubic (h + 1))
  have htotal : (h : ℝ) + 2 * (x : ℝ) = (n : ℝ) := by exact_mod_cast hn
  have hfix : 5 * (h : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show 5 * h ≤ 4 * n by omega)
  have hc := fifth_moving_cubic_le hfix htotal
  have hq := fifth_moving_quadratic_le (Nat.cast_nonneg n) (Nat.cast_nonneg h) hfix htotal
  let b := (h + 1) ^ 3 / 8 + 3 * (h + 1) + h * x ^ 2 + x ^ 2 + h * h + h + 3
  have hraw' : (dihedralLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hraw
  have he : (b : ℝ) ≤ dihedralFifthMovingExponent n := by
    dsimp only [b, dihedralFifthMovingExponent]
    have hh := cast_cube_div_eight_le (h + 1)
    push_cast at hh ⊢
    linarith only [hc, hq, hh, hfix]
  rw [← Real.rpow_natCast] at hraw'
  exact hraw'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

private noncomputable def normalTwoFifthMovingExponent (n : ℕ) : ℝ :=
  (9 / 125 : ℝ) * (n : ℝ) ^ 3 + (16 / 25 : ℝ) * (n : ℝ) ^ 2 + (12 / 5 : ℝ) * n

private theorem normal_two_fifth_moving_profile_weight_real_le {n h x w : ℕ} (hn : h + 2 * x = n)
    (hx : n ≤ 10 * x) (hw : w ≤ h) :
    (normalTwoLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ normalTwoFifthMovingExponent n := by
  have hraw := normal_two_profile_weight_le_power (x := x) hw (g_two_pow_le_rank_cubic h)
  have htotal : (h : ℝ) + 2 * (x : ℝ) = (n : ℝ) := by exact_mod_cast hn
  have hfix : 5 * (h : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show 5 * h ≤ 4 * n by omega)
  have hc := fifth_moving_cubic_le hfix htotal
  have hhs : (h : ℝ) ≤ 4 * (n : ℝ) / 5 := by linarith only [hfix]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) h) hhs 2
  let b := h ^ 3 / 8 + 3 * h + h * x ^ 2 + h * h
  have hraw' : (normalTwoLargeMovingProfileWeight h x w : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hraw
  have he : (b : ℝ) ≤ normalTwoFifthMovingExponent n := by
    dsimp only [b, normalTwoFifthMovingExponent]
    push_cast
    linarith only [hc, hsq, cast_cube_div_eight_le h, hfix]
  rw [← Real.rpow_natCast] at hraw'
  exact hraw'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

/-- From exponent 330, the dihedral profiles of moving rank at least one
fifth of the core exponent fit the restricted binary budget. -/
theorem dihedral_moving_profile_budget_tenth {n : ℕ} (hn : 330 ≤ n) :
    128 * dihedralMovingProfileSum 9 n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) := by
  apply moving_profile_budget (r := 9) (by omega) (by omega) _ (dihedralFifthMovingExponent n)
  · intro x hx w hw
    obtain ⟨hlower, hupper⟩ := mem_Icc.mp hx
    exact dihedral_fifth_moving_profile_weight_real_le (by omega) (by omega)
      (by have := mem_range.mp hw; omega)
  · have hnR : (330 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := sq_nonneg ((n : ℝ) - 330)
    have hc := mul_nonneg (sub_nonneg.mpr hnR) hs
    unfold dihedralFifthMovingExponent higmanExponent
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hnR, hs, hc]

/-- From exponent 315, the normal Sylow-two profiles of moving rank at
least one fifth of the binary order exponent fit the restricted budget. -/
theorem normal_two_moving_profile_budget_tenth {n : ℕ} (hn : 315 ≤ n) :
    128 * normalTwoMovingProfileSum 9 n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 2)) := by
  apply moving_profile_budget (r := 9) (by omega) (by omega) _ (normalTwoFifthMovingExponent n)
  · intro x hx w hw
    obtain ⟨hlower, hupper⟩ := mem_Icc.mp hx
    exact normal_two_fifth_moving_profile_weight_real_le (by omega) (by omega)
      (by have := mem_range.mp hw; omega)
  · have hnR : (315 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := sq_nonneg ((n : ℝ) - 315)
    have hc := mul_nonneg (sub_nonneg.mpr hnR) hs
    unfold normalTwoFifthMovingExponent higmanExponent
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hnR, hs, hc]

end Erdos1160

/-- info: 'Erdos1160.dihedral_large_moving_profile_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.dihedral_large_moving_profile_budget

/-- info: 'Erdos1160.normal_two_large_moving_profile_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_large_moving_profile_budget

/-- info: 'Erdos1160.dihedral_moving_profile_budget_tenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.dihedral_moving_profile_budget_tenth

/-- info: 'Erdos1160.normal_two_moving_profile_budget_tenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_moving_profile_budget_tenth
