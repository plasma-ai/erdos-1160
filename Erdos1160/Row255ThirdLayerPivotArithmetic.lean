module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-!
# Finite exponents for the order-two third layer at order `2^255`
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def rankOnePivotExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  Nat.clog 2 d + (k + ((k + 1) +
    ((Nat.clog 2 D * (k - 1) + (k - 1) * (D - (k - 1))) +
      2 * (D - (d - 1) * (d - 1 - 1) / 2))))

private def chooseThree (d : ℕ) : ℕ := d.descFactorial 3 / 6

private theorem choose_three_eq_chooseThree (d : ℕ) : d.choose 3 = chooseThree d :=
  Nat.choose_eq_descFactorial_div_factorial d 3

private def largePivotExponent (d k r : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  (r * D - (chooseThree d - chooseThree (d - r))) +
    ((Nat.clog 2 D * (k - r) + (k - r) * (D - (k - r))) + (D + k))

private theorem pow_le_pow_clog_mul (b s : ℕ) :
    b ^ s ≤ (2 : ℕ) ^ (Nat.clog 2 b * s) :=
  (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) b) s).trans_eq (Nat.pow_mul (2 : ℕ) (Nat.clog 2 b) s).symm

private theorem rankOnePivotProduct_le_pow (d k : ℕ) :
    let D := d * (d + 1) / 2
    d * (2 ^ k * (2 ^ (k + 1) *
      ((D ^ (k - 1) * 2 ^ ((k - 1) * (D - (k - 1)))) * 2 ^ (2 * (D - (d - 1).choose 2))))) ≤
      2 ^ rankOnePivotExponent d k := by
  let D := d * (d + 1) / 2
  have hd : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) d
  have hD := pow_le_pow_clog_mul D (k - 1)
  dsimp only
  calc
    _ ≤ 2 ^ Nat.clog 2 d * (2 ^ k * (2 ^ (k + 1) *
        ((2 ^ (Nat.clog 2 D * (k - 1)) * 2 ^ ((k - 1) * (D - (k - 1)))) *
          2 ^ (2 * (D - (d - 1).choose 2))))) :=
      Nat.mul_le_mul hd
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD))))
    _ = _ := by simp only [← Nat.pow_add, rankOnePivotExponent, D, Nat.choose_two_right]

private theorem largePivotProduct_le_pow (d k r : ℕ) :
    let D := d * (d + 1) / 2
    2 ^ (r * D - (d.choose 3 - (d - r).choose 3)) *
      ((D ^ (k - r) * 2 ^ ((k - r) * (D - (k - r)))) * (2 ^ D * 2 ^ k)) ≤
      2 ^ largePivotExponent d k r := by
  let D := d * (d + 1) / 2
  have hD := pow_le_pow_clog_mul D (k - r)
  dsimp only
  calc
    _ ≤ 2 ^ (r * D - (d.choose 3 - (d - r).choose 3)) *
        ((2 ^ (Nat.clog 2 D * (k - r)) * 2 ^ ((k - r) * (D - (k - r)))) * (2 ^ D * 2 ^ k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD))
    _ = _ := by simp only [← Nat.pow_add, largePivotExponent, D, choose_three_eq_chooseThree]

private theorem rankOnePivotExponent_row255_certificate :
    ∀ a : Fin 256, a.val + 3 ≤ 255 →
      rankOnePivotExponent (a.val + 1) (255 - (a.val + 1) - 1) ≤ 1201633 := by
  decide +kernel

private def largePivotCoarseExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D + (Nat.clog 2 D * k + (D + k))

private theorem largePivotExponent_le_coarse (d k r : ℕ) (hr : r ≤ k) :
    largePivotExponent d k r ≤ largePivotCoarseExponent d k := by
  let D := d * (d + 1) / 2
  let S := chooseThree d - chooseThree (d - r)
  have hsum : r * D + (k - r) * D = k * D := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hr]
  have hbin : (r * D - S) + (k - r) * (D - (k - r)) ≤ k * D :=
    (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_eq hsum
  have hlog : Nat.clog 2 D * (k - r) ≤ Nat.clog 2 D * k :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc
    _ = ((r * D - S) + (k - r) * (D - (k - r))) +
        (Nat.clog 2 D * (k - r) + (D + k)) := by
      dsimp only [largePivotExponent, D, S]
      ac_rfl
    _ ≤ k * D + (Nat.clog 2 D * k + (D + k)) :=
      Nat.add_le_add hbin (Nat.add_le_add_right hlog _)
    _ = _ := rfl

private theorem largePivotCoarseExponent_row255_certificate :
    ∀ d : Fin 256, d.val < 153 ∨ 185 < d.val →
      largePivotCoarseExponent d.val (255 - d.val - 1) ≤ 1201859 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem largePivotNearRange_row255_certificate :
    ∀ a : Fin 33, ∀ r : Fin 102, 2 ≤ r.val → r.val ≤ 255 - (153 + a.val) - 1 →
      largePivotExponent (153 + a.val) (255 - (153 + a.val) - 1) r.val ≤ 1201859 := by
  decide +kernel

private theorem largePivotExponent_row255_le (d r : Fin 256)
    (hr : 2 ≤ r.val) (hrk : r.val ≤ 255 - d.val - 1) :
    largePivotExponent d.val (255 - d.val - 1) r.val ≤ 1201859 := by
  by_cases h : d.val < 153 ∨ 185 < d.val
  · exact (largePivotExponent_le_coarse _ _ _ hrk).trans
      (largePivotCoarseExponent_row255_certificate d h)
  · let a : Fin 33 := ⟨d.val - 153, by omega⟩
    let r' : Fin 102 := ⟨r.val, by omega⟩
    have hd : 153 + a.val = d.val := by dsimp [a]; omega
    have hbound := largePivotNearRange_row255_certificate a r' hr (by rwa [hd])
    rwa [hd] at hbound

set_option exponentiation.threshold 1201876 in
/-- Each rank-one pairing summand at order `2^255` is at most `2^1201633`. -/
theorem rankOnePivotProduct_row255_le (a : Fin 256) (ha : a.val + 3 ≤ 255) :
    let d := a.val + 1
    let k := 255 - d - 1
    let D := d * (d + 1) / 2
    d * (2 ^ k * (2 ^ (k + 1) *
      ((D ^ (k - 1) * 2 ^ ((k - 1) * (D - (k - 1)))) * 2 ^ (2 * (D - a.val.choose 2))))) ≤
      2 ^ 1201633 := by
  dsimp only
  have h := rankOnePivotProduct_le_pow (a.val + 1) (255 - (a.val + 1) - 1)
  simp only [Nat.add_sub_cancel] at h
  exact h.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (rankOnePivotExponent_row255_certificate a ha))

set_option exponentiation.threshold 1201876 in
/-- Each pairing summand of rank at least two at order `2^255` is at most `2^1201859`. -/
theorem largePivotProduct_row255_le (d r : Fin 256)
    (hr : 2 ≤ r.val) (hrk : r.val ≤ 255 - d.val - 1) :
    let k := 255 - d.val - 1
    let D := d.val * (d.val + 1) / 2
    2 ^ (r.val * D - (d.val.choose 3 - (d.val - r.val).choose 3)) *
      ((D ^ (k - r.val) * 2 ^ ((k - r.val) * (D - (k - r.val)))) * (2 ^ D * 2 ^ k)) ≤
      2 ^ 1201859 :=
  (largePivotProduct_le_pow d.val (255 - d.val - 1) r.val).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (largePivotExponent_row255_le d r hr hrk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankOnePivotProduct_row255_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankOnePivotProduct_row255_le

/-- info: 'Erdos1160.Higman.largePivotProduct_row255_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.largePivotProduct_row255_le
