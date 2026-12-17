module

public import Erdos1160.MixedQuadraticDihedralWeights
public import Erdos1160.HigmanNormalCyclicFourLower

import Erdos1160.HigmanGeometricCardinality
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The arithmetic budget for mixed dihedral groups with central elementary squares
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

private theorem binaryInvolutionSum_le (f : ℕ) :
    binaryInvolutionSum f ≤ (f / 2 + 1) * (4 * 2 ^ (f * f / 2)) := by
  unfold binaryInvolutionSum
  calc
    _ ≤ ∑ _r : Fin (f / 2 + 1), 4 * 2 ^ (f * f / 2) := by
      apply sum_le_sum
      intro r _
      have hr : 2 * r.val ≤ f := by have := r.isLt; omega
      have hfr : f - r.val + r.val = f := by omega
      have hg := gaussCard_le_four_pow f (f - r.val)
      rw [← gaussProduct_eq_gaussCard, Nat.sub_sub_self (by omega : r.val ≤ f)] at hg
      have hp : ∏ i : Fin r.val, (2 ^ (f - r.val) - 2 ^ i.val) ≤
          2 ^ ((f - r.val) * r.val) := by
        calc
          _ ≤ ∏ _i : Fin r.val, 2 ^ (f - r.val) := prod_le_prod fun _ _ => Nat.sub_le _ _
          _ = _ := by simp [← pow_mul]
      have he : (f - r.val) * r.val + (f - r.val) * r.val ≤ f * f / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        have hh : ((f - r.val : ℕ) : ℤ) + r.val = f := by exact_mod_cast hfr
        have hsq := sq_nonneg (((f - r.val : ℕ) : ℤ) - r.val)
        have h : ((f - r.val : ℕ) : ℤ) * r.val * 4 ≤ (f : ℤ) * f := by
          rw [← hh]
          nlinarith only [hsq]
        have h' : (f - r.val) * r.val * 4 ≤ f * f := by exact_mod_cast h
        omega
      calc
        _ ≤ (4 * 2 ^ ((f - r.val) * r.val)) * 2 ^ ((f - r.val) * r.val) :=
          Nat.mul_le_mul hg hp
        _ ≤ _ := by
          rw [mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos he)
    _ = _ := by simp

private theorem mixedQuadraticDihedralWeight_le {n d k : ℕ} (hdn : d ≤ n) (hkd : 2 * k ≤ d) :
    let f := d - 2 * k
    let z := n - d
    let e := z * mixedQuadraticDihedralSpectralCap d k +
      (z * max (f + 1) k + f) + f * f / 2 + k * k
    mixedQuadraticDihedralWeight n d k ≤ 16 * (n + 1) * 2 ^ e := by
  dsimp only
  let f := d - 2 * k
  let z := n - d
  have hb : binaryInvolutionSum f ≤ (n + 1) * (4 * 2 ^ (f * f / 2)) :=
    (binaryInvolutionSum_le f).trans (Nat.mul_le_mul_right _ (by dsimp [f]; omega))
  have hg := gaussCard_le_four_pow (2 * k) k
  rw [← gaussProduct_eq_gaussCard, show 2 * k - k = k by omega] at hg
  unfold mixedQuadraticDihedralWeight mixedQuadraticDihedralFibreWeight
  change 2 ^ (z * mixedQuadraticDihedralSpectralCap d k) * min
    (binaryInvolutionSum f * gaussProduct (2 * k) k * 2 ^ (z * max (f + 1) k + f)) _ ≤ _
  calc
    _ ≤ 2 ^ (z * mixedQuadraticDihedralSpectralCap d k) *
        ((n + 1) * (4 * 2 ^ (f * f / 2)) * (4 * 2 ^ (k * k)) *
          2 ^ (z * max (f + 1) k + f)) :=
      Nat.mul_le_mul_left _ ((min_le_left _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hg)))
    _ = _ := by simp only [pow_add]; ring

private theorem cast_nat_div_le (a : ℕ) : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
  have h : ((a / 2 : ℕ) : ℝ) * 2 ≤ a := by exact_mod_cast Nat.div_mul_le_self a 2
  linarith only [h]

private theorem mixed_quadratic_dihedral_exponent_le {n d k : ℕ} (hn : 32 ≤ n)
    (hdn : d ≤ n) (hk : 1 ≤ k) (hkd : 2 * k ≤ d) :
    let f := d - 2 * k
    let z := n - d
    let e := z * mixedQuadraticDihedralSpectralCap d k +
      (z * max (f + 1) k + f) + f * f / 2 + k * k
    (n : ℝ) + 11 + (e : ℝ) ≤ higmanExponent (n + 3) := by
  dsimp only
  let f : ℕ := d - 2 * k
  let z : ℕ := n - d
  let c := mixedQuadraticDihedralSpectralCap d k
  let m := max (f + 1) k
  change (n : ℝ) + 11 + ((z * c + (z * m + f) + f * f / 2 + k * k : ℕ) : ℝ) ≤ _
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkdR : 2 * (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hmf : (m : ℝ) ≤ d - 1 := by
    have h : m + 1 ≤ d := by
      dsimp [m, f]
      omega
    have h' : (m : ℝ) + 1 ≤ d := by exact_mod_cast h
    linarith only [h']
  have hfR : (f : ℝ) + 2 * k = d := by
    exact_mod_cast (show f + 2 * k = d by dsimp [f]; omega)
  have hzR : (z : ℝ) + d = n := by
    exact_mod_cast (show z + d = n by dsimp [z]; omega)
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hmixed : (f : ℝ) * f / 2 + (k : ℝ) * k + f ≤ (d : ℝ) * d / 2 - d + 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ 2 * (d : ℝ) - 3 * k - 1 by
      linarith only [hkdR, hkR])
    rw [← hfR] at h ⊢
    nlinarith only [h]
  have hhalf := cast_nat_div_le (f * f)
  rw [Nat.cast_mul] at hhalf
  unfold higmanExponent
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hd : 7 ≤ d
  · have hchoose : 2 * d - 2 ≤ (d + 1).choose 2 := by
      apply Nat.cast_le (α := ℝ).mp
      rw [Nat.cast_sub (by omega), Nat.cast_choose_two]
      push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (show 0 ≤ (d : ℝ) - 3 by linarith)]
    have hc : (c : ℝ) ≤ ((d : ℝ) + 1) * d / 2 - (2 * d - 2) := by
      have h : c ≤ (d + 1).choose 2 - (2 * d - 2) := by
        simpa only [c, mixedQuadraticDihedralSpectralCap, ite_eq_left hd] using
          (min_le_right (d * (max (d - 2 * k) k + 1) / 2) ((d + 1).choose 2 - (2 * d - 2)))
      have h' := Nat.cast_le (α := ℝ).mpr h
      rw [Nat.cast_sub hchoose, Nat.cast_sub (by omega), Nat.cast_choose_two] at h'
      push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h'
      linarith only [h']
    have hcost := mul_le_mul_of_nonneg_left (add_le_add hc hmf) hz0
    -- Shift the mixed exponent to a cubic with a fixed total dimension.
    let x : ℝ := (d : ℝ) - 1 / 2
    let t : ℝ := (z : ℝ) + 1
    have hcube : t * x ^ 2 / 2 ≤ (2 / 27 : ℝ) * ((n : ℝ) + 1 / 2) ^ 3 := by
      have hx : 0 ≤ x := by dsimp [x]; linarith only [hkdR, hkR]
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hpoly := mul_nonneg (sq_nonneg (x - 2 * t)) (show 0 ≤ 4 * x + t by positivity)
      have hxt : x + t = (n : ℝ) + 1 / 2 := by dsimp [x, t]; linarith only [hzR]
      rw [← hxt]
      nlinarith only [hpoly]
    dsimp only [t, x] at hcube
    have hzd := mul_nonneg hz0 (show 0 ≤ (d : ℝ) by positivity)
    have hdiff := sq_nonneg ((n : ℝ) - 32)
    have haux : (z : ℝ) ≤ n := by linarith only [hzR, Nat.cast_nonneg (α := ℝ) d]
    nlinarith only [hcost, hmixed, hhalf, hcube, hdiff, hnR, haux, hz0, hkR, hkdR]
  · have hdR : (d : ℝ) ≤ 6 := by exact_mod_cast (show d ≤ 6 by omega)
    have hc : (c : ℝ) ≤ 15 := by
      change ((mixedQuadraticDihedralSpectralCap d k : ℕ) : ℝ) ≤ 15
      rw [mixedQuadraticDihedralSpectralCap, ite_eq_right hd]
      change ((d * (max f k + 1) / 2 : ℕ) : ℝ) ≤ 15
      have hm' : max f k + 1 ≤ 5 := by dsimp [f]; omega
      have hm'R : (max f k : ℝ) + 1 ≤ 5 := by exact_mod_cast hm'
      have h := cast_nat_div_le (d * (max f k + 1))
      push_cast at h
      have h' := mul_le_mul hdR hm'R (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
      linarith only [h, h']
    have hcost : (z : ℝ) * ((c : ℝ) + m) ≤ (n : ℝ) * 20 := by
      have haux : (z : ℝ) ≤ n := by linarith only [hzR, Nat.cast_nonneg (α := ℝ) d]
      exact mul_le_mul haux (show (c : ℝ) + m ≤ 20 by linarith only [hc, hmf, hdR])
        (by positivity) (by positivity)
    have hpoly := mul_nonneg (show 0 ≤ (n : ℝ) - 32 by linarith) (sq_nonneg ((n : ℝ) - 32))
    have hdprod := mul_nonneg (show 0 ≤ 6 - (d : ℝ) by linarith)
      (show 0 ≤ (d : ℝ) by positivity)
    have hdsq : (d : ℝ) * d / 2 - d + 1 ≤ 13 := by
      nlinarith only [hdR, hdprod]
    nlinarith only [hcost, hmixed, hhalf, hdsq, hnR, hpoly, sq_nonneg ((n : ℝ) - 32)]

private theorem profile_prefactor_le (n : ℕ) (hn : 16 ≤ n) : (n + 1) ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hg : (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := by
      have hnZ : (16 : ℤ) ≤ n := by exact_mod_cast hn
      have h : 0 ≤ (n : ℤ) - 16 := sub_nonneg.mpr hnZ
      have hs := sq_nonneg ((n : ℤ) - 16)
      have ht := mul_nonneg h hs
      exact_mod_cast (show ((n : ℤ) + 2) ^ 3 ≤ 2 * ((n : ℤ) + 1) ^ 3 by
        nlinarith only [h, hs, ht])
    calc
      _ ≤ 2 * (n + 1) ^ 3 := hg
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

private theorem profile_sum_budget_large {n : ℕ} (hn : 32 ≤ n) :
    (128 : ℝ) * mixedQuadraticDihedralProfileSum n ≤ (2 : ℝ) ^ higmanExponent (n + 3) := by
  let P := (n : ℝ) + 1
  let B := (2 : ℝ) ^ higmanExponent (n + 3)
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hcard (a b : ℕ) (hb : b ≤ n) : (#(Icc a b) : ℝ) ≤ P := by
    have h : #(Icc a b) ≤ n + 1 := by
      rw [Nat.card_Icc]
      omega
    dsimp only [P]
    exact_mod_cast h
  have hterm (d k : ℕ) (hd : d ∈ Icc 2 n) (hk : k ∈ Icc 1 (d / 2)) :
      128 * (mixedQuadraticDihedralWeight n d k : ℝ) ≤ B / P ^ 2 := by
    have hdn := (mem_Icc.mp hd).2
    have hkk := (mem_Icc.mp hk).1
    have hkd : 2 * k ≤ d := by have := (mem_Icc.mp hk).2; omega
    let f := d - 2 * k
    let z := n - d
    let e := z * mixedQuadraticDihedralSpectralCap d k +
      (z * max (f + 1) k + f) + f * f / 2 + k * k
    have hraw : (mixedQuadraticDihedralWeight n d k : ℝ) ≤ 16 * P * (2 : ℝ) ^ e := by
      dsimp only [P]
      exact_mod_cast mixedQuadraticDihedralWeight_le hdn hkd
    have hpref : P ^ 3 ≤ (2 : ℝ) ^ n := by
      dsimp only [P]
      exact_mod_cast profile_prefactor_le n (by omega)
    have he : (n : ℝ) + 11 + (e : ℝ) ≤ higmanExponent (n + 3) :=
      mixed_quadratic_dihedral_exponent_le hn hdn hkk hkd
    apply (le_div_iff₀ (by positivity : 0 < P ^ 2)).mpr
    calc
      _ ≤ 128 * (16 * P * (2 : ℝ) ^ e) * P ^ 2 := by gcongr
      _ = 2048 * P ^ 3 * (2 : ℝ) ^ e := by ring
      _ ≤ 2048 * (2 : ℝ) ^ n * (2 : ℝ) ^ e := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) + 11 + (e : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        norm_num [Real.rpow_natCast]
        ring
      _ ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hrank (d : ℕ) (hd : d ∈ Icc 2 n) :
      (∑ k ∈ Icc 1 (d / 2), 128 * (mixedQuadraticDihedralWeight n d k : ℝ)) ≤ B / P := by
    have hdn := (mem_Icc.mp hd).2
    calc
      _ ≤ ∑ _k ∈ Icc 1 (d / 2), B / P ^ 2 := sum_le_sum fun k hk => hterm d k hd hk
      _ = (#(Icc 1 (d / 2)) : ℝ) * (B / P ^ 2) := by simp
      _ ≤ P * (B / P ^ 2) := mul_le_mul_of_nonneg_right (hcard 1 _ (by omega)) (by positivity)
      _ = B / P := by field_simp
  unfold mixedQuadraticDihedralProfileSum
  push_cast only [Nat.cast_sum]
  simp only [mul_sum]
  calc
    _ ≤ ∑ _d ∈ Icc 2 n, B / P := sum_le_sum fun d hd => hrank d hd
    _ = (#(Icc 2 n) : ℝ) * (B / P) := by simp
    _ ≤ P * (B / P) := mul_le_mul_of_nonneg_right (hcard 2 n le_rfl) (by positivity)
    _ = B := by field_simp

private def mixedQuadraticDihedralHigmanFloor (n : ℕ) : ℕ :=
  (2 * n ^ 3 + 6 * n ^ 2 - (12 * n + 90)) / 27

private theorem mixed_quadratic_dihedral_higman_floor_le {n : ℕ} (hn : 13 ≤ n) :
    (mixedQuadraticDihedralHigmanFloor n : ℝ) ≤ higmanExponent (n + 3) := by
  have hnR : (13 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff := sq_nonneg ((n : ℝ) - 13)
  have hcube := mul_nonneg (show 0 ≤ (n : ℝ) - 13 by linarith) hdiff
  have hnonneg : 12 * n + 90 ≤ 2 * n ^ 3 + 6 * n ^ 2 := by
    apply Nat.cast_le (α := ℝ).mp
    push_cast
    nlinarith only [hnR, hdiff, hcube]
  let a := 2 * n ^ 3 + 6 * n ^ 2 - (12 * n + 90)
  have h : ((a / 27 : ℕ) : ℝ) * 27 ≤ a := by exact_mod_cast Nat.div_mul_le_self a 27
  change ((a / 27 : ℕ) : ℝ) ≤ _
  dsimp only [a] at h
  rw [Nat.cast_sub hnonneg] at h
  unfold higmanExponent
  push_cast at h ⊢
  linarith only [h]

/-- Kernel evaluation of the rank-profile sums below the polynomial cutoff. -/
private theorem profile_sum_budget_small (i : Fin 19) :
    128 * mixedQuadraticDihedralProfileSum (13 + i.val) ≤
      2 ^ mixedQuadraticDihedralHigmanFloor (13 + i.val) := by
  have h : ∀ j : Fin 19, 128 * mixedQuadraticDihedralProfileSum (13 + j.val) ≤
      2 ^ mixedQuadraticDihedralHigmanFloor (13 + j.val) := by decide +kernel
  exact h i

/-- The mixed central-square rank profiles use at most one part in 128 of the
binary groups outside the normal cyclic order-four replacement. -/
theorem mixed_quadratic_dihedral_profile_budget {n : ℕ} (hn : 13 ≤ n) :
    128 * mixedQuadraticDihedralProfileSum n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) := by
  have h : (128 : ℝ) * mixedQuadraticDihedralProfileSum n ≤ (2 : ℝ) ^ higmanExponent (n + 3) := by
    by_cases hlarge : 32 ≤ n
    · exact profile_sum_budget_large hlarge
    · let i : Fin 19 := ⟨n - 13, by omega⟩
      have hi : 13 + i.val = n := by dsimp [i]; omega
      have hsmall := profile_sum_budget_small i
      rw [hi] at hsmall
      calc
        _ ≤ (2 : ℝ) ^ mixedQuadraticDihedralHigmanFloor n := by exact_mod_cast hsmall
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mixed_quadratic_dihedral_higman_floor_le hn)
  exact_mod_cast h.trans (higman_lower_bound_outside_normal_cyclic_four (by omega : 7 ≤ n + 3))

end Erdos1160

/-- info: 'Erdos1160.mixed_quadratic_dihedral_profile_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_quadratic_dihedral_profile_budget
