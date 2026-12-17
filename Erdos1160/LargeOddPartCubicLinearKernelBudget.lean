module

public import Erdos1160.PrimeGroupCode
public import Erdos1160.Reduction
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large odd-part counts with a cubic and linear odd Hall kernel bound
-/

@[expose] public section

namespace Erdos1160

/-- The binary exponent and the logarithmic odd weight fit the Higman budget
when the binary upper bound applies at the actual complement. -/
private theorem higmanExponent_cubicLinearKernel_high (a s : ℕ) (hs : 5 ≤ s) (hm : 130 ≤ a + s) :
    higmanExponent (a + 1) + (s : ℝ) ^ 3 / 15 + 2 * s + 2 * a * s + 2 * (a + s : ℕ) ≤
      higmanExponent (a + s) := by
  let x : ℝ := a
  let y : ℝ := s
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 5 ≤ y := by dsimp [y]; exact_mod_cast hs
  have hy₀ : 0 ≤ y := by positivity
  let A := 2 / 9 * (y - 1)
  let B := 2 * y ^ 2 / 9 - 26 * y / 9 - 4 / 3
  let C := y ^ 3 / 135 - 4 * y ^ 2 / 9 - 34 * y / 9 + 4 / 27
  have hgap : higmanExponent (a + s) -
      (higmanExponent (a + 1) + (s : ℝ) ^ 3 / 15 + 2 * s + 2 * a * s + 2 * (a + s : ℕ)) =
        A * x ^ 2 + B * x + C := by
    dsimp [higmanExponent, A, B, C, x, y]
    push_cast
    ring
  rw [← sub_nonneg, hgap]
  have hA : 8 / 9 ≤ A := by dsimp [A]; linarith only [hy]
  by_cases hlarge : 70 ≤ s
  · have hy70 : 0 ≤ y - 70 := by
      exact sub_nonneg.mpr (by dsimp [y]; exact_mod_cast hlarge)
    have hB : B = 2 / 9 * (y - 70) ^ 2 + 254 / 9 * (y - 70) + 7968 / 9 := by
      dsimp [B]
      ring
    have hC : C = (y - 70) ^ 3 / 135 + 10 / 9 * (y - 70) ^ 2 +
        386 / 9 * (y - 70) + 296 / 3 := by
      dsimp [C]
      ring
    have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 8 / 9).trans hA
    rw [hB, hC]
    positivity
  · have hy70 : y ≤ 70 := by dsimp [y]; exact_mod_cast (show s ≤ 70 by omega)
    have hx60 : 60 ≤ x := by dsimp [x]; exact_mod_cast (show 60 ≤ a by omega)
    have hB : -11 ≤ B := by
      dsimp [B]
      nlinarith only [sq_nonneg (y - 13 / 2)]
    have hC : -2443 ≤ C := by
      have hsquare : y ^ 2 ≤ 70 ^ 2 := pow_le_pow_left₀ hy₀ hy70 2
      have hcube : 0 ≤ y ^ 3 := by positivity
      dsimp [C]
      linarith only [hsquare, hcube, hy70]
    have hlower : 8 / 9 * x ^ 2 - 11 * x - 2443 ≤ A * x ^ 2 + B * x + C := by
      have hax := mul_le_mul_of_nonneg_right hA (sq_nonneg x)
      have hbx := mul_le_mul_of_nonneg_right hB hx
      linarith only [hax, hbx, hC]
    apply le_trans ?_ hlower
    have hxshift : 0 ≤ x - 60 := sub_nonneg.mpr hx60
    have heq : 8 / 9 * x ^ 2 - 11 * x - 2443 =
        8 / 9 * (x - 60) ^ 2 + 287 / 3 * (x - 60) + 97 := by ring
    rw [heq]
    positivity

/-- At a small binary complement, the triangular presentation bound at the actual
order fits the Higman budget without moving the complement up to the threshold. -/
private theorem higmanExponent_cubicLinearKernel_small (a s m : ℕ) (h : a + s = m)
    (hm : 256 ≤ m) (ha : 11 * a ≤ 8 * m) :
    ((a + 1).choose 3 : ℝ) + (s : ℝ) ^ 3 / 15 + 2 * s + 2 * a * s + 2 * m ≤ higmanExponent m := by
  let x : ℝ := a
  let y : ℝ := s
  let u : ℝ := m
  have hu : 256 ≤ u := by dsimp [u]; exact_mod_cast hm
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hu₀ : 0 ≤ u := by positivity
  have hsum : x + y = u := by dsimp [x, y, u]; exact_mod_cast h
  have hx11 : 11 * x ≤ 8 * u := by dsimp [x, u]; exact_mod_cast ha
  have hx' : x ≤ 8 * u / 11 := by linarith only [hx11]
  have hxu : x ≤ u := by linarith only [hsum, hy]
  have hyu : y ≤ u := by linarith only [hsum, hx]
  have hc : ((a + 1).choose 3 : ℝ) ≤ (x + 1) ^ 3 / 6 := by
    simpa [x, Nat.factorial] using (Nat.choose_le_pow_div (α := ℝ) 3 (a + 1))
  have hcube : x ^ 3 / 6 + y ^ 3 / 15 ≤ u ^ 3 / 15 := by
    have hxsq := pow_le_pow_left₀ hx hx' 2
    have hxmix := mul_le_mul_of_nonneg_right hx' hu₀
    have hcoef : 0 ≤ u ^ 2 / 5 - x ^ 2 / 10 - x * u / 5 := by
      nlinarith only [hxsq, hxmix, sq_nonneg u]
    rw [show y = u - x by linarith only [hsum]]
    nlinarith only [mul_nonneg hx hcoef]
  have haction : 2 * x * y ≤ u ^ 2 / 2 := by
    rw [← hsum]
    nlinarith only [sq_nonneg (x - y)]
  have hsmall : ((a + 1).choose 3 : ℝ) + y ^ 3 / 15 + 2 * y + 2 * x * y + 2 * u ≤
      u ^ 3 / 15 + u ^ 2 + 9 * u / 2 + 1 / 6 := by
    nlinarith only [hc, hcube, haction, pow_le_pow_left₀ hx hxu 2, hxu, hyu]
  apply hsmall.trans
  change u ^ 3 / 15 + u ^ 2 + 9 * u / 2 + 1 / 6 ≤
    2 / 27 * u ^ 3 - 4 / 9 * u ^ 2 + 2 / 9 * u - 2
  nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hu) hu₀,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]

/-- A complement below the threshold can use the bound at the threshold
when the odd kernel accounts for at most three elevenths of the exponent. -/
private theorem higmanExponent_cubicLinearKernel_plateau (a s M m : ℕ) (h : a + s = m)
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hs : 11 * s ≤ 3 * m) :
    higmanExponent (M + 1) + (s : ℝ) ^ 3 / 15 + 2 * s + 2 * a * s + 2 * m ≤ higmanExponent m := by
  let x : ℝ := a
  let y : ℝ := s
  let u : ℝ := m
  let v : ℝ := (M : ℝ) + 1
  let w : ℝ := (55 / 56 : ℝ) * u + 1
  let J (z : ℝ) := 2 / 27 * z ^ 3 - 4 / 9 * z ^ 2 + 2 / 9 * z - 2
  have hu : 256 ≤ u := by dsimp [u]; exact_mod_cast hm
  have hu₀ : 0 ≤ u := by positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hsum : x + y = u := by dsimp [x, y, u]; exact_mod_cast h
  have hvw : v ≤ w := by
    have hM' : 56 * (M : ℝ) ≤ 55 * u := by dsimp [u]; exact_mod_cast hM
    dsimp [v, w]
    linarith only [hM']
  have hw6 : 6 ≤ w := by dsimp [w]; linarith only [hu]
  have hv₀ : 0 ≤ v := by dsimp [v]; positivity
  have hw₀ : 0 ≤ w := by linarith only [hw6]
  have hmono : J v ≤ J w := by
    have hwshift := sub_nonneg.mpr hw6
    have hcoef : 0 ≤ w * (w - 6) + v * (w - 6) + v ^ 2 + 3 := by positivity
    dsimp [J]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) hcoef]
  have hys : y ≤ 3 * u / 11 := by
    have hs' : 11 * y ≤ 3 * u := by dsimp [y, u]; exact_mod_cast hs
    linarith only [hs']
  have hyu : y ≤ u := by linarith only [hys, hu₀]
  have hcube : y ^ 3 ≤ (3 * u / 11) ^ 3 := pow_le_pow_left₀ hy hys 3
  have haction : 2 * x * y ≤ 48 * u ^ 2 / 121 := by
    have hleft : 0 ≤ 3 * u / 11 - y := sub_nonneg.mpr hys
    have hright : 0 ≤ 8 * u / 11 - y := by linarith only [hys, hu₀]
    rw [show x = u - y by linarith only [hsum]]
    nlinarith only [mul_nonneg hleft hright]
  have hgap : J w + (3 * u / 11) ^ 3 / 15 + 48 * u ^ 2 / 121 + 4 * u ≤ J u := by
    have hshift : 0 ≤ u - 256 := sub_nonneg.mpr hu
    have h₁ : 0 ≤ u ^ 3 / 400 - 64 * u ^ 2 / 100 := by
      nlinarith only [mul_nonneg hshift (sq_nonneg u)]
    have h₂ : 0 ≤ u ^ 2 / 76 - 64 * u / 19 := by
      nlinarith only [mul_nonneg hshift hu₀]
    dsimp [J, w]
    nlinarith only [h₁, h₂, pow_nonneg hu₀ 3, sq_nonneg u, hu₀]
  have hvJ : higmanExponent (M + 1) = J v := by
    simp only [higmanExponent, J, v, Nat.cast_add, Nat.cast_one]
  rw [hvJ]
  change J v + y ^ 3 / 15 + 2 * y + 2 * x * y + 2 * u ≤ J u
  linarith only [hmono, hcube, haction, hgap, hyu]

private theorem mul_large_order_count_le_of_cubic_linear_kernel_bound {M C m L n : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hclasses : ∀ a b : ℕ, 17 ≤ b → Odd b →
      (f (b * 2 ^ a) : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
        (b : ℝ) ^ (2 * a) * g (2 ^ a))
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m)
    (hn : 1 ≤ n) (hnm : n < 2 ^ m) (hb : 17 ≤ oddPart n) :
    L * 2 ^ m * f n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let b := oddPart n
  let s := m - a
  let w : ℝ := (s : ℝ) ^ 3 / 15 + 2 * s + 2 * a * s
  have hb17 : 17 ≤ b := hb
  have heq : 2 ^ a * b = n := two_pow_mul_oddPart n
  have halt : a + 4 < m := by
    have hb16 : (2 : ℕ) ^ 4 ≤ b := by omega
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hb16).trans_lt (heq ▸ hnm)
  have hs : 5 ≤ s := by dsimp [s]; omega
  have hsa : a + s = m := Nat.add_sub_of_le (by omega)
  have hbs : b ≤ 2 ^ s := by
    have h : 2 ^ a * b < 2 ^ a * 2 ^ s := by
      rw [heq, ← pow_add, hsa]
      exact hnm
    exact (Nat.lt_of_mul_lt_mul_left h).le
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hlog₀ : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) hb₁
  have hlogs : Real.logb 2 b ≤ s := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hbs
  have hkernel : (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 3 / 15 + 2 * s) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcubic := pow_le_pow_left₀ hlog₀ hlogs 3
    linarith only [hcubic, hlogs]
  have haction : (b : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (2 * (a : ℝ) * s) := by
    have hbr : (b : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hbs
    calc
      _ ≤ ((2 : ℝ) ^ s) ^ (2 * a) := pow_le_pow_left₀ (by positivity) hbr _
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; congr 1; ring
  have hcount : (f n : ℝ) ≤ (2 : ℝ) ^ w * g (2 ^ a) := by
    have h := hclasses a b hb17 (odd_oddPart (by omega : n ≠ 0))
    rw [mul_comm b (2 ^ a), heq] at h
    calc
      _ ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) * (b : ℝ) ^ (2 * a) * g (2 ^ a) := h
      _ ≤ (2 : ℝ) ^ ((s : ℝ) ^ 3 / 15 + 2 * s) * (2 : ℝ) ^ (2 * (a : ℝ) * s) * g (2 ^ a) := by
        gcongr
      _ = _ := by rw [← Real.rpow_add two_pos]
  have hupper (k : ℕ) (hk : M ≤ k + 1) :
      (g (2 ^ k) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (k + 1) :=
    (hpower k hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (sub_le_self _ (Nat.cast_nonneg k))) (Nat.cast_nonneg C))
  have hcomplement : ∃ e : ℝ, (g (2 ^ a) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + w + 2 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hsmall : 11 * a ≤ 8 * m
    · have hcode : (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ ((a + 1).choose 3 : ℝ) := by
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Real.rpow_natCast]
        exact_mod_cast (PrimePresentation.g_prime_pow_le (p := 2) (n := a))
      have hC : 1 ≤ C := by
        by_contra! hc
        have hz : C = 0 := by omega
        have h₀ := hupper M (by omega)
        rw [hz, Nat.cast_zero, zero_mul] at h₀
        have h₁ : (1 : ℝ) ≤ g (2 ^ M) := by exact_mod_cast one_le_g (Nat.two_pow_pos M)
        linarith only [h₀, h₁]
      refine ⟨(a + 1).choose 3, hcode.trans ?_, ?_⟩
      · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC)
      · have h := higmanExponent_cubicLinearKernel_small a s m hsa hm hsmall
        dsimp [w]
        linarith only [h]
    · by_cases hacut : M ≤ a + 1
      · refine ⟨higmanExponent (a + 1), hupper a hacut, ?_⟩
        have h := higmanExponent_cubicLinearKernel_high a s hs (by omega)
        rw [hsa] at h
        dsimp [w]
        linarith only [h]
      · have hmono : (g (2 ^ a) : ℝ) ≤ g (2 ^ M) := by
          exact_mod_cast g_pow_mono (show a ≤ M by omega)
        refine ⟨higmanExponent (M + 1), hmono.trans (hupper M (by omega)), ?_⟩
        have h := higmanExponent_cubicLinearKernel_plateau a s M m hsa hm hM (by omega)
        dsimp [w]
        linarith only [h]
  obtain ⟨e, he, hgap⟩ := hcomplement
  have hweighted : (f n : ℝ) ≤ C * (2 : ℝ) ^ (e + w) := by
    calc
      _ ≤ (2 : ℝ) ^ w * g (2 ^ a) := hcount
      _ ≤ (2 : ℝ) ^ w * (C * (2 : ℝ) ^ e) := by gcongr
      _ = _ := by rw [Real.rpow_add two_pos e w]; ring
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * f n ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (e + w)) := by
        gcongr
      _ = (L * C : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (e + w) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (e + w) := by
        gcongr
      _ = (2 : ℝ) ^ (e + w + 2 * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_natCast] at hre
  exact_mod_cast hre

open Finset in
/-- A kernel class bound with cubic coefficient one fifteenth and linear
coefficient two fits any fixed share of the large odd-part tail. -/
theorem mul_sum_large_classes_le_of_cubic_linear_kernel_bound {M C m L : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hclasses : ∀ a b : ℕ, 17 ≤ b → Odd b →
      (f (b * 2 ^ a) : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
        (b : ℝ) ^ (2 * a) * g (2 ^ a))
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, f n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n
  have hcount : S.card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn', hb⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hn'
      exact mul_large_order_count_le_of_cubic_linear_kernel_bound hpower hclasses hm hM hbudget hn1 hnm hb
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_classes_le_of_cubic_linear_kernel_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_classes_le_of_cubic_linear_kernel_bound
