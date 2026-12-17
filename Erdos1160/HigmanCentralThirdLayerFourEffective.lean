module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanJacobiRankThreeArithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The order-four central third layer with a scalar pairing of rank at least
three fits the effective exponent with ten bits available for combining cases. -/
theorem gWith_centralThirdLayerFourLargeScalar_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerFourLargeScalar (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 3 ≤ d.val ∧ d.val + 5 ≤ n}
  let C (d : I) :=
    classesWith (fun G => Group.rank G = d.val.val ∧ HasCentralThirdLayerFourLargeScalar G) (2 ^ n)
  let : ∀ d, Finite (C d) := fun _ => classesWith_finite _ _
  let code (p : Σ d, C d) := p.2.val
  have hcover : classesWith HasCentralThirdLayerFourLargeScalar (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    obtain ⟨hd, hs⟩ := rank_bounds_of_centralThirdLayerFourLargeScalar hG hP
    let i : I := ⟨⟨Group.rank G, by omega⟩, hd, hs⟩
    exact ⟨⟨i, ⟨cls G, G, ⟨hG, rfl, hP⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith HasCentralThirdLayerFourLargeScalar (2 ^ n) ≤ Nat.card (Σ d, C d) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (Nat.card (C i) : ℝ) ≤ ((n : ℝ) + 1) * B := by
    let d := i.val.val
    let k := n - d - 2
    have hd : 3 ≤ d := i.property.1
    have hs : d + 5 ≤ n := i.property.2
    have hk : 3 ≤ k := by dsimp only [k]; omega
    have hdk : d + k + 2 = n := by dsimp only [k]; omega
    have hcarg : (2 + k) + d = n := by omega
    have hx := raw_rank_three_exponent_le_effective (r := 3) hn le_rfl hd hk hdk
    have hc := gWith_centralThirdLayerFourLargeScalar_le d k
    rw [hcarg] at hc
    let E := (k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - 3).choose 3)
    calc
      _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ ((n : ℝ) + 1) * B := by
        have hdn : d ≤ n := by omega
        have hEA : (E : ℝ) ≤ A := by
          dsimp [E, A]
          linarith only [hx]
        exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hdn)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)
  calc
    _ ≤ (Nat.card (Σ d, C d) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, ((n : ℝ) + 1) * B := Finset.sum_le_sum fun i _ => hcount i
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

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le_effective
