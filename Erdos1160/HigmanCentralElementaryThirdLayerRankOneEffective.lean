module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankOne
public import Erdos1160.Hypotheses

import Erdos1160.HigmanCentralThirdLayerSixteenRankOneEffective
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective bounds for central elementary rank-one profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Above the lower cutoff for middle ranks, reallocating all but four of
the third-layer coordinates to the second layer only increases the bound. -/
theorem centralElementaryRankOneExponent_le_orderSixteen {n d k t : ℕ}
    (hn : 72 ≤ n) (hmid : n < 6 * d) (ht : 4 ≤ t) (hk : t ≤ k) (hdk : d + k + t = n) :
    centralElementaryThirdLayerRankOneExponent t d k ≤
      centralElementaryThirdLayerRankOneExponent 4 d (k + t - 4) := by
  let D := d * (d + 1) / 2
  let S := (d - 1).choose 2
  have hD : S ≤ D := by
    have h := Nat.choose_le_choose 2 (show d - 1 ≤ d + 1 by omega)
    rw [Nat.choose_two_right (d + 1), Nat.add_sub_cancel, Nat.mul_comm (d + 1) d] at h
    exact h
  have hS : k + t ≤ S := by
    have h : 5 * d ≤ S := by
      dsimp only [S]
      rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      exact (show 5 * d * 2 ≤ 12 * (d - 2) by omega).trans
        (Nat.mul_le_mul_right _ (show 12 ≤ d - 1 by omega))
    exact (show k + t ≤ 5 * d by omega).trans h
  have hnorm {a b : ℕ} (hab : a ≤ b) (hsum : b + a ≤ S) :
      centralElementaryThirdLayerRankOneExponent a d b = (b + a) * D - a * (S - (b + a)) := by
    have hsave := (Nat.mul_le_mul_left a hD).trans (Nat.mul_le_mul_right D hab)
    have hmix := Nat.mul_le_mul_left a hsum
    rw [Nat.mul_add] at hmix
    change b * D - a * S + a * D + a * b + a * a = (b + a) * D - a * (S - (b + a))
    rw [Nat.add_mul b a D, Nat.mul_sub_left_distrib, Nat.mul_add a b a]
    omega
  have hsum : k + t - 4 + 4 = k + t := by omega
  have hs : k + t - 4 + 4 ≤ S := by rwa [hsum]
  rw [hnorm hk hS, hnorm (show 4 ≤ k + t - 4 by omega) hs, hsum]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ht) _

/-- Every admissible third-layer dimension has the same effective profile
bound, leaving two rank-index factors. -/
theorem centralElementaryRankOneExponent_le_effective {n d k t : ℕ}
    (hn : 256 ≤ n) (hmid : n < 6 * d) (ht : 4 ≤ t) (hk : t ≤ k) (hdk : d + k + t = n) :
    (centralElementaryThirdLayerRankOneExponent t d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  have h := centralElementaryRankOneExponent_le_orderSixteen (by omega) hmid ht hk hdk
  have h' := raw_order_sixteen_rankOne_exponent_le_effective (d := d) (k := k + t - 4)
    hn (by omega) (by omega) (by omega)
  exact (show (centralElementaryThirdLayerRankOneExponent t d k : ℝ) ≤
    (centralElementaryThirdLayerRankOneExponent 4 d (k + t - 4) : ℝ) by exact_mod_cast h).trans h'

/-- All central elementary third layers of dimension at least four with
scalar rank one share one effective allocation once the first layer is in
the middle rank range. -/
theorem gWith_centralElementaryThirdLayerRankOneMiddle_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (fun G => ∃ s, 4 ≤ s + 1 ∧ HasCentralElementaryThirdLayerRankOne s G ∧
      n < 6 * Group.rank G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  classical
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  let I := {i : Fin (n + 1) // 4 ≤ i.val + 1}
  let P (i : I) (G : FiniteGrp.{0}) :=
    HasCentralElementaryThirdLayerRankOne i.val.val G ∧ n < 6 * Group.rank G
  have hA : 0 ≤ A := by
    have h := raw_order_sixteen_rankOne_exponent_le_effective (d := 2) (k := n - 6)
      hn (by decide) (by omega) (by omega)
    exact (by positivity : (0 : ℝ) ≤ centralThirdLayerSixteenRankOneExponent 2 (n - 6)).trans h
  have hcount (i : I) : gWith (P i) (2 ^ n) ≤ (n + 1) * 2 ^ E := by
    refine gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound (s := i.val.val)
      n E (fun d => n < 6 * d) ?_
    intro d k hdk _ hk hm
    exact Nat.le_floor (centralElementaryRankOneExponent_le_effective hn hm i.property hk hdk)
  have hI : Fintype.card I ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin (n + 1)))
  have hsum : gWith (fun G => ∃ s, 4 ≤ s + 1 ∧ HasCentralElementaryThirdLayerRankOne s G ∧
      n < 6 * Group.rank G) (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ E := calc
    _ ≤ ∑ i : I, gWith (P i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover P
      intro G hG h
      obtain ⟨s, hs, h, hm⟩ := h
      obtain ⟨d, k, hdk, _, _⟩ := centralElementaryRankOneThirdLayer_chart_cover hG h
      exact ⟨⟨⟨s, by omega⟩, hs⟩, h, hm⟩
    _ ≤ ∑ _i : I, (n + 1) * 2 ^ E := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * ((n + 1) * 2 ^ E) := by simp
    _ ≤ (n + 1) ^ 2 * 2 ^ E := by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hI
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith (fun G => ∃ s, 4 ≤ s + 1 ∧ HasCentralElementaryThirdLayerRankOne s G ∧
      n < 6 * Group.rank G) (2 ^ n) ≤ 2 ^ (2 * n + E) := by
    rw [pow_add]
    exact hsum.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp [A] at hfloor
      linarith)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralElementaryThirdLayerRankOneMiddle_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralElementaryThirdLayerRankOneMiddle_le_effective
