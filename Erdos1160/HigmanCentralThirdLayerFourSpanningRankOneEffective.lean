module

public import Erdos1160.HigmanCentralThirdLayerFourSpanningRankOne
public import Erdos1160.HigmanJacobiOrderFourLowArithmetic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The spanning rank-one commutator profile fits the effective count
after summing over generating ranks. -/
theorem gWith_centralThirdLayerFourSpanningRankOne_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerFourSpanningRankOne (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 4 ≤ n}
  let Q (d : I) (G : FiniteGrp.{0}) :=
    Group.rank G = d.val.val ∧ HasCentralThirdLayerFourSpanningRankOne G
  let : Fintype I := Fintype.ofFinite I
  have htotal := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (fun G hG hP => by
    obtain ⟨hd, hs⟩ := rank_bounds_of_centralThirdLayerFourSpanningRankOne hG hP
    exact ⟨⟨⟨Group.rank G, by omega⟩, hd, hs⟩, rfl, hP⟩)
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let B := (2 : ℝ) ^ A
  have hcount (i : I) : (gWith (Q i) (2 ^ n) : ℝ) ≤ B := by
    let d := i.val.val
    let k := n - d - 2
    have hs : d + 4 ≤ n := i.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 2 = n := by dsimp [k]; omega
    have horder : (2 + k) + d = n := by omega
    have hx := raw_order_four_low_exponent_le_effective (a := 0) hn i.property.1 hdk (Nat.zero_le _)
    have hc := gWith_centralThirdLayerFourSpanningRankOne_le i.property.1 hk
    rw [horder] at hc
    let E := (k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2
    calc
      _ ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
      _ ≤ B := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp [E, A]
        simp only [add_zero] at hx
        linarith only [hx]
  calc
    _ ≤ (↑(∑ d : I, gWith (Q d) (2 ^ n)) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (gWith (Q d) (2 ^ n) : ℝ) := by push_cast; rfl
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

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourSpanningRankOne_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourSpanningRankOne_le_effective
