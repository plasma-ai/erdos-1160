module

public import Erdos1160.SolvableBinaryCoreHallCount
public import Erdos1160.SolvableCoreHeavyArithmetic

import Erdos1160.ChiefFactorLogBound
import Erdos1160.HigmanBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The solvable contribution at orders with large binary part
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem gWith_solvable_binary_core_real_le {a q t : ℕ} (hq : Odd q)
    (hqt : q ≤ 2 ^ t) :
    (gWith (fun E => Group.IsSolvable E) (2 ^ a * q) : ℝ) ≤
      (g (2 ^ a) : ℝ) * (2 : ℝ) ^
        (a + (a : ℝ) ^ 2 + 2 * (a : ℝ) * t + 7 / 5 * (t : ℝ) ^ 3 + 18 * (t : ℝ) ^ 2) := by
  classical
  let D := range (min a (Nat.log 2 (q ^ 2)) + 1)
  let c : ℝ := (a : ℝ) ^ 2 + 2 * (a : ℝ) * t
  let e : ℝ := 7 / 5 * (t : ℝ) ^ 3 + 18 * (t : ℝ) ^ 2
  let B (u : ℕ) := chiefFactorEnvelope (2 ^ u * q) *
    (2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)))
  have hcount : (gWith (fun E => Group.IsSolvable E) (2 ^ a * q) : ℝ) ≤
      (g (2 ^ a) : ℝ) * ∑ u ∈ D, (B u : ℝ) := by
    exact_mod_cast gWith_solvable_le_relative_binary_core_hall (a := a) hq
  have hq2 : q ^ 2 ≤ 2 ^ (2 * t) := calc
    _ ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left hqt _
    _ = _ := by rw [← pow_mul, mul_comm t 2]
  have hqpos : 0 < q := hq.pos
  have hlog₀ : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q from hqpos))
  have hlogt : Real.logb 2 q ≤ t := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hqt
  have hbound (u : ℕ) (hu : u ∈ D) : (B u : ℝ) ≤ (2 : ℝ) ^ (c + e) := by
    have hu' : u ≤ min a (Nat.log 2 (q ^ 2)) := Nat.le_of_lt_succ (mem_range.mp hu)
    have hua : u ≤ a := hu'.trans (min_le_left _ _)
    have hut : u ≤ 2 * t := (hu'.trans (min_le_right _ _)).trans
      ((Nat.log_mono_right hq2).trans_eq (Nat.log_pow (by decide) _))
    have hutR : (u : ℝ) ≤ 2 * t := by exact_mod_cast hut
    have hu₀ : (0 : ℝ) ≤ u := by positivity
    have hUc := pow_le_pow_left₀ hu₀ hutR 3
    have hbc := pow_le_pow_left₀ hlog₀ hlogt 3
    have hquad := mul_le_mul
      (show (u : ℝ) + 2 / 3 * Real.logb 2 q ≤ 8 / 3 * t by linarith only [hutR, hlogt])
      (show (u : ℝ) + Real.logb 2 q ≤ 3 * t by linarith only [hutR, hlogt])
      (add_nonneg hu₀ hlog₀) (by positivity)
    have henvlog : Real.logb 2 (chiefFactorEnvelope (2 ^ u * q)) ≤ e := by
      apply (chiefFactorEnvelope_log_le hq).trans
      dsimp [e]
      nlinarith only [hUc, hbc, hquad, sq_nonneg (t : ℝ)]
    have henvpos : (0 : ℝ) < chiefFactorEnvelope (2 ^ u * q) := by
      exact_mod_cast chiefFactorEnvelope_pos (Nat.mul_pos (Nat.two_pow_pos u) hqpos)
    have henv : (chiefFactorEnvelope (2 ^ u * q) : ℝ) ≤ (2 : ℝ) ^ e :=
      (Real.logb_le_iff_le_rpow (by norm_num) henvpos).mp henvlog
    have hbin : a * u + (a - u) ^ 2 ≤ a ^ 2 := by
      rw [pow_two, pow_two]
      calc
        _ ≤ a * u + a * (a - u) := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
        _ = _ := by rw [← mul_add, show u + (a - u) = a by omega]
    have haction : q ^ (2 * (a - u)) ≤ 2 ^ (2 * a * t) := calc
      _ ≤ (2 ^ t) ^ (2 * (a - u)) := Nat.pow_le_pow_left hqt _
      _ ≤ (2 ^ t) ^ (2 * a) := Nat.pow_le_pow_right (Nat.two_pow_pos t)
        (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      _ = _ := by rw [← pow_mul, mul_comm t (2 * a)]
    have hrelNat : 2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)) ≤ 2 ^ (a ^ 2 + 2 * a * t) := by
      rw [pow_add (2 : ℕ) (a ^ 2) (2 * a * t)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbin) haction
    have hrel : ((2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)) : ℕ) : ℝ) ≤ 2 ^ c := by
      have hc : c = ((a ^ 2 + 2 * a * t : ℕ) : ℝ) := by
        dsimp [c]
        push_cast
        ring
      rw [hc, Real.rpow_natCast]
      exact_mod_cast hrelNat
    dsimp only [B]
    rw [Nat.cast_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm ((2 : ℝ) ^ c)]
    exact mul_le_mul henv hrel (by positivity) (by positivity)
  have hD : (D.card : ℝ) ≤ (2 : ℝ) ^ (a : ℝ) := by
    rw [Real.rpow_natCast]
    have hn : D.card ≤ 2 ^ a := by
      dsimp [D]
      rw [card_range]
      exact (Nat.succ_le_succ (min_le_left _ _)).trans
        (Nat.succ_le_of_lt (show a < 2 ^ a from Nat.lt_two_pow_self))
    exact_mod_cast hn
  have hsum : ∑ u ∈ D, (B u : ℝ) ≤ (2 : ℝ) ^ (a + c + e) := calc
    _ ≤ ∑ _ ∈ D, (2 : ℝ) ^ (c + e) := sum_le_sum hbound
    _ = D.card * (2 : ℝ) ^ (c + e) := by simp
    _ ≤ (2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ (c + e) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
  refine hcount.trans (mul_le_mul_of_nonneg_left (hsum.trans_eq ?_) (by positivity))
  congr 1
  dsimp [c, e]
  ring

private theorem mul_solvable_core_order_count_le_of_higman_gap {M C L a q t : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1) (hm : 7 ≤ a + t)
    (hq : Odd q) (hqt : q ≤ 2 ^ t) (hbudget : L * C ≤ 2 ^ (a + t))
    (hgap : higmanExponent (a + 1) + (a : ℝ) ^ 2 + a + 2 * a * t + 7 / 5 * (t : ℝ) ^ 3 +
      18 * (t : ℝ) ^ 2 + 2 * ((a : ℝ) + t) ≤ higmanExponent (a + t)) :
    L * 2 ^ (a + t) * gWith (fun E => Group.IsSolvable E) (2 ^ a * q) ≤ g (2 ^ (a + t)) := by
  let w : ℝ := a + (a : ℝ) ^ 2 + 2 * (a : ℝ) * t + 7 / 5 * (t : ℝ) ^ 3 + 18 * (t : ℝ) ^ 2
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpower' : (g (2 ^ a) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (a + 1) :=
    (hpower a hcut).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ (a : ℝ) by positivity]))
      (by positivity))
  have hcount : (gWith (fun E => Group.IsSolvable E) (2 ^ a * q) : ℝ) ≤
      C * (2 : ℝ) ^ (higmanExponent (a + 1) + w) := by
    refine (gWith_solvable_binary_core_real_le (a := a) hq hqt).trans ?_
    rw [Real.rpow_add htwo (higmanExponent (a + 1)) w, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpower' (by positivity)
  have hgap' : higmanExponent (a + 1) + w + 2 * ((a + t : ℕ) : ℝ) ≤ higmanExponent (a + t) := by
    push_cast
    dsimp [w]
    linarith only [hgap]
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ ((a + t : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ ((a + t : ℕ) : ℝ) *
      gWith (fun E => Group.IsSolvable E) (2 ^ a * q) ≤ g (2 ^ (a + t)) := calc
    _ ≤ (L : ℝ) * (2 : ℝ) ^ ((a + t : ℕ) : ℝ) *
        (C * (2 : ℝ) ^ (higmanExponent (a + 1) + w)) := by gcongr
    _ = ((L : ℝ) * C) * ((2 : ℝ) ^ ((a + t : ℕ) : ℝ) *
        (2 : ℝ) ^ (higmanExponent (a + 1) + w)) := by ring
    _ ≤ (2 : ℝ) ^ ((a + t : ℕ) : ℝ) * ((2 : ℝ) ^ ((a + t : ℕ) : ℝ) *
        (2 : ℝ) ^ (higmanExponent (a + 1) + w)) :=
      mul_le_mul_of_nonneg_right hbudgetR (by positivity)
    _ = (2 : ℝ) ^ (higmanExponent (a + 1) + w + 2 * ((a + t : ℕ) : ℝ)) := by
      rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ higmanExponent (a + t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap'
    _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal


/-- At a binary-heavy order, the solvable count fits the stated per-order
share of the Higman lower bound. -/
theorem mul_solvable_core_binary_heavy_order_count_le {M C L a q t : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1)
    (ha : 65536 ≤ a) (ht : 6 ≤ t) (htop : 2 * t ≤ a)
    (hq : Odd q) (hqt : q ≤ 2 ^ t) (hbudget : L * C ≤ 2 ^ (a + t)) :
    L * 2 ^ (a + t) * gWith (fun E => Group.IsSolvable E) (2 ^ a * q) ≤ g (2 ^ (a + t)) :=
  mul_solvable_core_order_count_le_of_higman_gap hpower hcut (by omega) hq hqt hbudget
    (higmanExponent_solvable_core_binary_heavy a t ha ht htop)

/-- For the narrower relative range, the same solvable count applies
down to the strict finite-to-tail join. -/
theorem mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le {M C L a q t : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1)
    (ha : 183 ≤ a) (ht : 6 ≤ t) (htop : 5 * t ≤ 2 * a)
    (hq : Odd q) (hqt : q ≤ 2 ^ t) (hbudget : L * C ≤ 2 ^ (a + t)) :
    L * 2 ^ (a + t) * gWith (fun E => Group.IsSolvable E) (2 ^ a * q) ≤ g (2 ^ (a + t)) :=
  mul_solvable_core_order_count_le_of_higman_gap hpower hcut (by omega) hq hqt hbudget
    (higmanExponent_solvable_core_binary_heavy_of_five_mul_le a t ha ht htop)

end Erdos1160

/-- info: 'Erdos1160.mul_solvable_core_binary_heavy_order_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_solvable_core_binary_heavy_order_count_le

/-- info: 'Erdos1160.mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le
