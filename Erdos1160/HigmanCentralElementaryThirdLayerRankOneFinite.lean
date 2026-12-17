module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankOne
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Finite bounds for larger central elementary rank-one third layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The union of central elementary rank-one profiles with at least five
third-layer coordinates. -/
def HasLargeCentralElementaryThirdLayerRankOne (G : FiniteGrp.{0}) : Prop :=
  ∃ s, 5 ≤ s + 1 ∧ HasCentralElementaryThirdLayerRankOne s G

private theorem rankOneExponent_le_endpoint (d m t : ℕ) (ht : 5 ≤ t) (hk : t ≤ m - t) :
    centralElementaryThirdLayerRankOneExponent t d (m - t) ≤
      max (centralElementaryThirdLayerRankOneExponent 5 d (m - 5))
        (centralElementaryThirdLayerRankOneExponent (m / 2) d (m - m / 2)) := by
  let D := d * (d + 1) / 2
  let S := (d - 1).choose 2
  have hSD : S ≤ D := by
    have h := Nat.choose_le_choose 2 (show d - 1 ≤ d + 1 by omega)
    rw [Nat.choose_two_right (d + 1), Nat.add_sub_cancel, Nat.mul_comm (d + 1) d] at h
    exact h
  have hcast {s : ℕ} (hs : s ≤ m - s) (hsm : s ≤ m) :
      (centralElementaryThirdLayerRankOneExponent s d (m - s) : ℤ) =
        (m : ℤ) * (D : ℤ) + (s : ℤ) * ((m : ℤ) - (S : ℤ)) := by
    have hsave := (Nat.mul_le_mul_left s hSD).trans (Nat.mul_le_mul_right D hs)
    change (↑((m - s) * D - s * S + s * D + s * (m - s) + s * s) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_sub hsave, Nat.cast_mul, Nat.cast_sub hsm]
    ring
  by_cases hSm : S ≤ m
  · apply le_max_of_le_right
    have hcoeff : 0 ≤ (m : ℤ) - (S : ℤ) := sub_nonneg.mpr (by exact_mod_cast hSm)
    have hle : (t : ℤ) ≤ (↑(m / 2) : ℤ) := by exact_mod_cast (show t ≤ m / 2 by omega)
    have hprod := mul_le_mul_of_nonneg_right hle hcoeff
    have hle' : (centralElementaryThirdLayerRankOneExponent t d (m - t) : ℤ) ≤
        (centralElementaryThirdLayerRankOneExponent (m / 2) d (m - m / 2) : ℤ) := by
      rw [hcast hk (by omega), hcast (show m / 2 ≤ m - m / 2 by omega) (by omega)]
      exact add_le_add (le_refl _) hprod
    exact_mod_cast hle'
  · apply le_max_of_le_left
    have hcoeff : (m : ℤ) - (S : ℤ) ≤ 0 := sub_nonpos.mpr
      (by exact_mod_cast (show m ≤ S by omega))
    have hprod := mul_le_mul_of_nonpos_right (show (5 : ℤ) ≤ t by exact_mod_cast ht) hcoeff
    have hle' : (centralElementaryThirdLayerRankOneExponent t d (m - t) : ℤ) ≤
        (centralElementaryThirdLayerRankOneExponent 5 d (m - 5) : ℤ) := by
      rw [hcast hk (by omega), hcast (show 5 ≤ m - 5 by omega) (by omega)]
      exact add_le_add (le_refl _) hprod
    exact_mod_cast hle'

private def fastRankOneExponent (t d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - t * ((d - 1) * (d - 1 - 1) / 2) + t * D + t * k + t * t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem largeRankOneFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 1 ≤ d.val → d.val + 10 ≤ n.val →
      let m := n.val - d.val
      max (fastRankOneExponent 5 d.val (m - 5))
          (fastRankOneExponent (m / 2) d.val (m - m / 2)) +
        2 * Nat.clog 2 (n.val + 1) + 1151 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

private theorem largeRankOneExponent_le_finite {n d k t : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + t = n) (hd : 1 ≤ d) (ht : 5 ≤ t) (hk : t ≤ k) :
    centralElementaryThirdLayerRankOneExponent t d k + 2 * Nat.clog 2 (n + 1) + 1151 ≤
      twoGroupBound n / 4 := by
  have hcert := largeRankOneFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 10 ≤ n; omega)
  let m := n - d
  change max (fastRankOneExponent 5 d (m - 5))
      (fastRankOneExponent (m / 2) d (m - m / 2)) +
      2 * Nat.clog 2 (n + 1) + 1151 ≤ twoGroupBound n / 4 at hcert
  have hmk : m - t = k := by dsimp [m]; omega
  have h := rankOneExponent_le_endpoint d m t ht (by rwa [hmk])
  rw [hmk] at h
  have he (a b : ℕ) : centralElementaryThirdLayerRankOneExponent a d b =
      fastRankOneExponent a d b := by
    simp only [centralElementaryThirdLayerRankOneExponent, fastRankOneExponent, Nat.choose_two_right]
  rw [he]
  simp only [he] at h
  omega

/-- All third-layer dimensions at least five leave 1151 bits of slack
after both rank-index factors have been charged. -/
theorem gWith_largeCentralElementaryThirdLayerRankOne_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasLargeCentralElementaryThirdLayerRankOne (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 1151) := by
  classical
  let B := 2 * Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 1151)
  let I := {i : Fin (n + 1) // 5 ≤ i.val + 1}
  let P (i : I) (G : FiniteGrp.{0}) := HasCentralElementaryThirdLayerRankOne i.val.val G ∧ True
  have hB : B + 1151 ≤ twoGroupBound n / 4 := by
    have h := largeRankOneExponent_le_finite hlo hhi (d := 1) (k := n - 6) (t := 5)
      (by omega) (by decide) (by decide) (by omega)
    dsimp [B]
    omega
  have hcount (i : I) : gWith (P i) (2 ^ n) ≤ (n + 1) * 2 ^ E := by
    refine gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound (s := i.val.val)
      n E (fun _ => True) ?_
    intro d k hdk hd hk _
    have h := largeRankOneExponent_le_finite hlo hhi hdk hd i.property hk
    dsimp [E, B]
    omega
  have hI : Fintype.card I ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin (n + 1)))
  have hcard : (n + 1) ^ 2 ≤ 2 ^ B := by
    rw [show B = Nat.clog 2 (n + 1) * 2 by exact Nat.mul_comm _ _, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  calc
    _ ≤ ∑ i : I, gWith (P i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover P
      intro G hG h
      obtain ⟨s, hs, h⟩ := h
      obtain ⟨d, k, hdk, _, _⟩ := centralElementaryRankOneThirdLayer_chart_cover hG h
      exact ⟨⟨⟨s, by omega⟩, hs⟩, h, trivial⟩
    _ ≤ ∑ _i : I, (n + 1) * 2 ^ E := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * ((n + 1) * 2 ^ E) := by simp
    _ ≤ (n + 1) ^ 2 * 2 ^ E := by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hI
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeCentralElementaryThirdLayerRankOne_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeCentralElementaryThirdLayerRankOne_le_finite
