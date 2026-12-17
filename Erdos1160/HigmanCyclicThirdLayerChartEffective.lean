module

public import Erdos1160.HigmanCyclicThirdLayerJacobiCount
public import Erdos1160.HigmanJacobiRankThreeArithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Large-rank cyclic charts count every family they cover at the
effective upper-bound scale. -/
theorem gWith_largeRankCyclicThirdLayerChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 2 = n ∧ 3 ≤ d ∧ 3 ≤ k ∧ HasLargeRankCyclicThirdLayerChart d k G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 3 ≤ d.val ∧ d.val + 5 ≤ n}
  let Q (i : I) := HasLargeRankCyclicThirdLayerChart i.val.val (n - i.val.val - 2)
  let : Fintype I := Fintype.ofFinite I
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    have hd₅ : d + 5 ≤ n := by omega
    let i : I := ⟨⟨d, by omega⟩, hd, hd₅⟩
    refine ⟨i, ?_⟩
    change HasLargeRankCyclicThirdLayerChart d (n - d - 2) G
    rwa [show n - d - 2 = k by omega])
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (gWith (Q i) (2 ^ n) : ℝ) ≤ ((n : ℝ) + 1) * B := by
    let d := i.val.val
    let k := n - d - 2
    have hd : 3 ≤ d := i.property.1
    have hs : d + 5 ≤ n := i.property.2
    have hk : 3 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 2 = n := by dsimp [k]; omega
    have horder : (2 + k) + d = n := by omega
    have hx := raw_rank_three_exponent_le_effective (r := 3) hn le_rfl hd hk hdk
    have hc := gWith_largeRankCyclicThirdLayerChart_le d k
    rw [horder] at hc
    let E := (k + 2) * (d * (d + 1) / 2) + 2 * k - (d.choose 3 - (d - 3).choose 3)
    let E' := (k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - 3).choose 3)
    have he : E ≤ E' := by
      dsimp [E, E']
      exact Nat.sub_le_sub_right (by omega) _
    have he' : (E : ℝ) ≤ E' := by exact_mod_cast he
    change (E' : ℝ) + (2 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n at hx
    have hEA : (E : ℝ) ≤ A := by dsimp [A]; linarith only [hx, he']
    calc
      _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ ((n : ℝ) + 1) * B := by
        have hdn : d ≤ n := by omega
        exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hdn)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : I, ((n : ℝ) + 1) * B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Fintype.card I : ℝ) * (((n : ℝ) + 1) * B) := by simp [nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ 2) * B := by
      have hI' : (Fintype.card I : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hI
      have h := mul_le_mul_of_nonneg_right hI' (show 0 ≤ ((n : ℝ) + 1) * B by positivity)
      simpa only [pow_two, mul_assoc] using h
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

/-- info: 'Erdos1160.Higman.gWith_largeRankCyclicThirdLayerChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeRankCyclicThirdLayerChartCover_le_effective
