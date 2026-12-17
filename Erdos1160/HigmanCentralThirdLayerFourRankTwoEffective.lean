module

public import Erdos1160.HigmanCentralThirdLayerFourRankTwoIntrinsic
public import Erdos1160.HigmanJacobiOrderFourLowArithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The groups with an elementary third layer of order four and a
scalar pairing of rank two fit the effective count after summing over generating ranks. -/
theorem gWith_centralThirdLayerFourRankTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerFourRankTwo (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 4 ≤ n}
  let C (d : I) := classesWith (fun G => Group.rank G = d.val.val ∧ HasCentralThirdLayerFourRankTwo G) (2 ^ n)
  let : ∀ d, Finite (C d) := fun _ => classesWith_finite _ _
  let code (p : Σ d, C d) := p.2.val
  have hcover : classesWith HasCentralThirdLayerFourRankTwo (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    obtain ⟨hd, hs⟩ := rank_bounds_of_centralThirdLayerFourRankTwo hG hP
    let i : I := ⟨⟨Group.rank G, by omega⟩, hd, hs⟩
    exact ⟨⟨i, ⟨cls G, G, ⟨hG, rfl, hP⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith HasCentralThirdLayerFourRankTwo (2 ^ n) ≤ Nat.card (Σ d, C d) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (Nat.card (C i) : ℝ) ≤ B := by
    let d := i.val.val
    let k := n - d - 2
    have hs : d + 4 ≤ n := i.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 2 = n := by dsimp [k]; omega
    have horder : (2 + k) + d = n := by omega
    have hx := raw_order_four_rank_two_exponent_le_effective hn i.property.1 hdk
    have hc := gWith_centralThirdLayerFourRankTwo_le i.property.1 hk
    rw [horder] at hc
    let E := (k + 2) * (d * (d + 1) / 2) + 2 * k + 2 * (d + k) - (d - 2) ^ 2
    calc
      _ ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
      _ ≤ B := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp [E, A]
        linarith only [hx]
  calc
    _ ≤ (Nat.card (Σ d, C d) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * B := by
      have hN := hI.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) + A) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [A]
      linarith only [show 0 ≤ (n : ℝ) by positivity]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourRankTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourRankTwo_le_effective
