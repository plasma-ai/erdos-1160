module

public import Erdos1160.HigmanNoncentralCyclicThirdLayerCount
public import Erdos1160.HigmanJacobiOrderFourLowArithmetic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Summing the cyclic charts over the generator dimension and the
normalized mixed-action rank retains the effective count bound. -/
theorem gWith_noncentralCyclicFourChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k r : ℕ, d + 1 + (k + 1) + 2 = n ∧ 1 ≤ d ∧ r ≤ d ∧
        HasNoncentralCyclicFourChart (d := d) (k := k) r G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) // 1 ≤ i.1.val ∧ i.1.val + 4 ≤ n}
  let Q (i : I) := HasNoncentralCyclicFourChart (d := i.val.1.val)
    (k := n - i.val.1.val - 4) i.val.2.val
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, r, hdk, hd, hr, h⟩ := hcover G hG hP
    have hd₄ : d + 4 ≤ n := by omega
    let i : I := ⟨(⟨d, by omega⟩, ⟨r, by omega⟩), hd, hd₄⟩
    refine ⟨i, ?_⟩
    change HasNoncentralCyclicFourChart (d := d) (k := n - d - 4) r G
    rwa [show n - d - 4 = k by omega])
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, pow_two, ← Nat.card_fin (n + 1), ← Nat.card_prod]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (gWith (Q i) (2 ^ n) : ℝ) ≤ B := by
    let d := i.val.1.val
    let k := n - d - 4
    have hd : 1 ≤ d := i.property.1
    have hde : d + 4 ≤ n := i.property.2
    have hdk : d + 1 + (k + 1) + 2 = n := by dsimp [k]; omega
    have horder : (2 + (k + 1)) + (d + 1) = n := by omega
    let E := (k + 1 + 2) * ((d + 1) * (d + 1 + 1) / 2) +
      2 * (k + 1) + (d + 1 + (k + 1)) - (d + 1 - 2) ^ 2
    have hx := raw_order_four_low_exponent_le_effective hn (by omega : 2 ≤ d + 1) hdk
      (show d + 1 + (k + 1) ≤ 4 * (d + 1 + (k + 1)) by omega)
    have hE : (E : ℝ) ≤ A := by
      change (E : ℝ) + (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n at hx
      dsimp [A]
      linarith only [hx]
    have hc := gWith_noncentralCyclicFourChart_le (k := k) hd i.val.2.val
    rw [horder] at hc
    calc
      _ ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ 2) * B := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hI
    _ ≤ (2 : ℝ) ^ (n * 2 : ℕ) * B := by
      rw [pow_mul]
      have hn' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [A, B]
      push_cast
      ring

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralCyclicFourChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralCyclicFourChartCover_le_effective
