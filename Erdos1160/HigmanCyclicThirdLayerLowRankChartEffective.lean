module

public import Erdos1160.HigmanCyclicThirdLayerChartEffective
public import Erdos1160.HigmanCyclicRankTwoStrict
public import Erdos1160.HigmanJacobiOrderFourLowArithmetic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A cyclic chart with one of the two low action ranks and the
corresponding square-parity coefficient constraints. -/
def HasLowRankCyclicThirdLayerChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ hk : 2 ≤ k, HasCyclicRankOneStrictChart d hk G ∨
    ∃ j : Fin k, (j.val = 0 ∨ j.val = 2) ∧ HasCyclicRankTwoStrictChart d hk j G

/-- At fixed dimensions the two low ranks use at most k+1 charts
with the same quadratic coefficient saving. -/
theorem gWith_lowRankCyclicThirdLayerChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasLowRankCyclicThirdLayerChart d k) (2 ^ ((2 + k) + d)) ≤
      (k + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  classical
  let J := {j : Fin k // j.val = 0 ∨ j.val = 2}
  let Q (j : Option J) (G : FiniteGrp.{0}) :=
    match j with
    | none => HasCyclicRankOneStrictChart d hk G
    | some i => HasCyclicRankTwoStrictChart d hk i.val G
  let B := 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2)
  have hcard : Fintype.card J ≤ k :=
    (Fintype.card_le_of_injective (Subtype.val : J → Fin k) Subtype.val_injective).trans_eq (Fintype.card_fin k)
  have hI : Fintype.card (Option J) ≤ k + 1 := by
    rw [Fintype.card_option]
    exact Nat.succ_le_succ hcard
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ ((2 + k) + d))
    (P := HasLowRankCyclicThirdLayerChart d k) (fun _ _ h => by
      obtain ⟨_, h | ⟨j, hj, h⟩⟩ := h
      · exact ⟨none, h⟩
      · exact ⟨some ⟨j, hj⟩, h⟩)
  have hb (j : Option J) : gWith (Q j) (2 ^ ((2 + k) + d)) ≤ B := by
    cases j with
    | none => exact gWith_cyclicRankOneStrictChart_le hd hk
    | some i => exact gWith_cyclicRankTwoStrictChart_le hd hk i.val i.property
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ ((2 + k) + d)) := hsum
    _ ≤ ∑ _i : Option J, B := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card (Option J) * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

/-- Low-rank cyclic charts count every family they cover at the
effective upper-bound scale. -/
theorem gWith_lowRankCyclicThirdLayerChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 2 = n ∧ 2 ≤ d ∧ 2 ≤ k ∧ HasLowRankCyclicThirdLayerChart d k G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 4 ≤ n}
  let Q (i : I) := HasLowRankCyclicThirdLayerChart i.val.val (n - i.val.val - 2)
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    have hd₄ : d + 4 ≤ n := by omega
    let i : I := ⟨⟨d, by omega⟩, hd, hd₄⟩
    refine ⟨i, ?_⟩
    change HasLowRankCyclicThirdLayerChart d (n - d - 2) G
    rwa [show n - d - 2 = k by omega])
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (gWith (Q i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) * B := by
    let d := i.val.val
    let k := n - d - 2
    have hd : 2 ≤ d := i.property.1
    have hs : d + 4 ≤ n := i.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 2 = n := by dsimp [k]; omega
    have horder : (2 + k) + d = n := by omega
    have hx := raw_order_four_low_exponent_le_effective (a := 0) hn hd hdk (Nat.zero_le _)
    have hc := gWith_lowRankCyclicThirdLayerChart_le hd hk
    rw [horder] at hc
    let E := (k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2
    have hEA : (E : ℝ) ≤ A := by
      dsimp [A, E]
      simp only [add_zero] at hx
      linarith only [hx]
    calc
      _ ≤ (((k + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ ((n : ℝ) + 1) * B := by
        have hkn : k ≤ n := by omega
        exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hkn)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) * B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ 2) * B := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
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

/-- info: 'Erdos1160.Higman.gWith_lowRankCyclicThirdLayerChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_lowRankCyclicThirdLayerChartCover_le_effective
