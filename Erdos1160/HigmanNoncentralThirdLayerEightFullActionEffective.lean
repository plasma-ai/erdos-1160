module

public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionCount
public import Erdos1160.HigmanNoncentralEightFullActionArithmetic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Reserve the generating-rank index and `j` further chart indices. -/
noncomputable def noncentralEightChartExponent (n j : ℕ) : ℝ :=
  higmanExponent (n + 1) - (n : ℝ) - (((j : ℝ) + 1) * (n : ℝ) + 10)

/-- Sum effective fixed-dimension chart bounds for a third layer of order eight. -/
theorem gWith_noncentralEightChartCover_le_effective
    (n dmin kmin j : ℕ) (P : FiniteGrp.{0} → Prop) (Q : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 3 = n ∧ dmin ≤ d ∧ kmin ≤ k ∧ Q d k G)
    (hcount : ∀ d k : ℕ, d + k + 3 = n → dmin ≤ d → kmin ≤ k →
      (gWith (Q d k) (2 ^ ((3 + k) + d)) : ℝ) ≤
        ((n : ℝ) + 1) ^ j * (2 : ℝ) ^ noncentralEightChartExponent n j) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // dmin ≤ d.val ∧ d.val + kmin + 3 ≤ n}
  let C (i : I) := Q i.val.val (n - i.val.val - 3)
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    have hdm : d + kmin + 3 ≤ n := by omega
    let i : I := ⟨⟨d, by omega⟩, hd, hdm⟩
    refine ⟨i, ?_⟩
    change Q d (n - d - 3) G
    rwa [show n - d - 3 = k by omega])
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ noncentralEightChartExponent n j
  have hfixed (i : I) : (gWith (C i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) ^ j * B := by
    let d := i.val.val
    let k := n - d - 3
    have hdm : d + kmin + 3 ≤ n := i.property.2
    have hk : kmin ≤ k := by dsimp [k]; omega
    have hdk : d + k + 3 = n := by dsimp [k]; omega
    have horder : (3 + k) + d = n := by omega
    have h := hcount d k hdk i.property.1 hk
    rw [horder] at h
    exact h
  calc
    _ ≤ (↑(∑ i, gWith (C i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (C i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) ^ j * B := Finset.sum_le_sum fun i _ => hfixed i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) ^ j * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ (j + 1)) * B := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ ≤ (2 : ℝ) ^ (n * (j + 1) : ℕ) * B := by
      rw [pow_mul]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [B, noncentralEightChartExponent]
      push_cast
      ring

/-- Allow any positive number of lower symplectic pairs and any mixed rank. -/
def HasFullActionNonabelianNoncentralEightCharts (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ p s : ℕ, 1 ≤ p ∧ 2 * p ≤ k ∧ s ≤ d - 2 ∧ s ≤ k - 2 * p ∧
    HasFullActionNonabelianNoncentralEightChart d k p s G

private theorem gWith_fullActionNonabelianNoncentralEightCharts_at_dims_le {n d k : ℕ}
    (hn : 256 ≤ n) (hd : 2 ≤ d) (hdk : d + k + 3 = n) :
    (gWith (HasFullActionNonabelianNoncentralEightCharts d k) (2 ^ ((3 + k) + d)) : ℝ) ≤
      ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ noncentralEightChartExponent n 3 := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) //
    1 ≤ i.1.val ∧ 2 * i.1.val ≤ k ∧ i.2.val ≤ d - 2 ∧ i.2.val ≤ k - 2 * i.1.val}
  let N := 2 ^ ((3 + k) + d)
  let Q (i : I) := HasFullActionNonabelianNoncentralEightChart d k i.val.1.val i.val.2.val
  have hsum := gWith_le_sum_of_order_cover Q (n := N)
    (P := HasFullActionNonabelianNoncentralEightCharts d k) (by
      rintro G _ ⟨p, s, hp, hpk, hsd, hsk, hchart⟩
      exact ⟨⟨(⟨p, by omega⟩, ⟨s, by omega⟩), hp, hpk, hsd, hsk⟩, hchart⟩)
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
      Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1) × Fin (n + 1)) Subtype.val_injective
  let B := (2 : ℝ) ^ noncentralEightChartExponent n 3
  have hfixed (i : I) : (gWith (Q i) N : ℝ) ≤ B := by
    let p := i.val.1.val
    let s := i.val.2.val
    have hp : 1 ≤ p := i.property.1
    have hk : 2 * p ≤ k := i.property.2.1
    let E := (k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * (2 * p)) -
      (2 * p) * ((d - 2) * (d - 1) / 2)
    have hc := gWith_fullActionNonabelianNoncentralEightChart_le (s := s) hd hk
    have he : E ≤ (k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 :=
      noncentral_eight_full_action_nonabelian_raw_le (by omega) hk
    have he' : (E : ℝ) ≤ ↑((k + 3) * (d * (d + 1) / 2) + 24 * k + 2 - (d - 7) ^ 2 : ℕ) :=
      Nat.cast_le.mpr he
    have hx := raw_noncentral_eight_full_action_exponent_le_effective hn hdk
    have heB : (E : ℝ) ≤ noncentralEightChartExponent n 3 := by
      unfold noncentralEightChartExponent
      norm_num only [Nat.cast_ofNat]
      linarith only [he', hx]
    calc
      _ ≤ (↑(2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) heB
  have hI' : (Fintype.card I : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hI
  calc
    _ ≤ (↑(∑ i, gWith (Q i) N) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) N : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hfixed i
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) ^ 3 * B := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hI'.trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by decide))

/-- The normalized full-action nonabelian-second-layer charts fit the effective tail. -/
theorem gWith_fullActionNonabelianNoncentralEightChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k p s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ 1 ≤ p ∧ 2 * p ≤ k ∧
        s ≤ d - 2 ∧ s ≤ k - 2 * p ∧ HasFullActionNonabelianNoncentralEightChart d k p s G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_noncentralEightChartCover_le_effective n 2 2 3 P HasFullActionNonabelianNoncentralEightCharts
  · intro G hG hP
    obtain ⟨d, k, p, s, hdk, hd, hp, hpk, hsd, hsk, hchart⟩ := hcover G hG hP
    exact ⟨d, k, hdk, hd, by omega, p, s, hp, hpk, hsd, hsk, hchart⟩
  · intro d k hdk hd _
    exact gWith_fullActionNonabelianNoncentralEightCharts_at_dims_le hn hd hdk

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralEightChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralEightChartCover_le_effective

/-- info: 'Erdos1160.Higman.gWith_fullActionNonabelianNoncentralEightChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_fullActionNonabelianNoncentralEightChartCover_le_effective
