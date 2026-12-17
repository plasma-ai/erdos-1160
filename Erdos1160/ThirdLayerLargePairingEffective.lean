module

public import Erdos1160.ThirdLayerLargePairingCount
public import Erdos1160.HigmanJacobiRawEffective

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

private theorem rank_succ_of_index_and_card {G : Type*} [Group G] (R : Subgroup G) {d n : ℕ}
    (hidx : R.index = 2 ^ d) (hcard : 2 ≤ Nat.card R) (hG : Nat.card G = 2 ^ n) : d + 1 ≤ n := by
  have hp : 2 ^ (d + 1) ≤ 2 ^ n := calc
    _ = 2 ^ d * 2 := pow_succ _ _
    _ = 2 * R.index := (Nat.mul_comm _ _).trans (congrArg (2 * ·) hidx.symm)
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hcard
    _ = _ := R.card_mul_index.trans hG
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hp

/-- The nontrivial third layer forces one more order-exponent bit beyond
the number of generators. -/
theorem thirdLayer_rank_succ_le_of_order {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n)
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) :
    Group.rank G + 1 ≤ n := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hidx : R.index = 2 ^ Group.rank G := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hcard : 2 ≤ Nat.card R := hP3.symm.trans_le (Subgroup.card_le_of_le (exponentTwoLayer_le R))
  exact rank_succ_of_index_and_card R hidx hcard hG

private theorem rank_bounds_of_largeThirdLayerPairing {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (hP : HasLargeThirdLayerPairing G) :
    2 ≤ Group.rank G ∧ Group.rank G + 1 ≤ n := by
  obtain ⟨e, c, hc, hr⟩ := hP
  have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hs := thirdLayer_rank_succ_le_of_order hG hP3
  let d := Group.rank G
  let k := n - d - 1
  have hs' : (k + 1) + d = n := by dsimp [k, d]; omega
  have hcard : Nat.card G = 2 ^ ((k + 1) + d) := by rwa [hs']
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_rank_order hcard (rfl : Group.rank G = d) hP3
  obtain ⟨_, hi, _, _⟩ := has_diagonalJacobiChart_of_pairing hd hk e c hc
  exact ⟨hr.trans hi, hs⟩

/-- The entire rank-at-least-two part of the noncentral third-layer profile
fits the effective exponent with ten bits available for combining cases. -/
theorem gWith_largeThirdLayerPairing_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasLargeThirdLayerPairing (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 1 ≤ n}
  let C (d : I) := classesWith (fun G => Group.rank G = d.val.val ∧ HasLargeThirdLayerPairing G) (2 ^ n)
  let : ∀ d, Finite (C d) := fun _ => classesWith_finite _ _
  let code (p : Σ d, C d) := p.2.val
  have hcover : classesWith HasLargeThirdLayerPairing (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    obtain ⟨hd, hs⟩ := rank_bounds_of_largeThirdLayerPairing hG hP
    let i : I := ⟨⟨Group.rank G, by omega⟩, hd, hs⟩
    exact ⟨⟨i, ⟨cls G, G, ⟨hG, rfl, hP⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith HasLargeThirdLayerPairing (2 ^ n) ≤ Nat.card (Σ d, C d) :=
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
    let k := n - d - 1
    have hdk : d + k + 1 = n := by
      have h := i.property.2
      dsimp [k, d]
      omega
    have hcarg : (k + 1) + d = n := by omega
    have hx := raw_rank_two_exponent_le_effective hn i.property.1 hdk
    have hc := gWith_largeThirdLayerPairing_le d k
    rw [hcarg] at hc
    let E := (k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2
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

/-- info: 'Erdos1160.Higman.gWith_largeThirdLayerPairing_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeThirdLayerPairing_le_effective
