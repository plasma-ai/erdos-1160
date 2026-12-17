module

public import Erdos1160.HigmanCentralThirdLayerSixteenMiddleScalarEffective
public import Erdos1160.HigmanSixteenMiddleScalarFinite

import all Erdos1160.HigmanCentralThirdLayerSixteenMiddleScalarEffective
import Mathlib.Data.Nat.Log

/-!
# Finite counts for central order-sixteen third layers with scalar ranks three through six
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The middle scalar ranks use at most `2^(U/4 - 85)` on each of the 209 finite rows. -/
theorem gWith_middleScalarSixteenThirdLayer_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 85) := by
  let B := 2 * Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 86)
  have hB : B + 86 ≤ twoGroupBound n / 4 := by
    have h := (sixteenMiddleScalarExponents_le_finite hlo hhi (d := 3) (k := n - 7)
      (r := 3) (by decide) (by decide) (by decide) (by omega) (by omega)).1
    change supportedExponent 3 (n - 7) 3 + B + 86 ≤ twoGroupBound n / 4 at h
    omega
  have hcount := gWith_middleScalarSixteenThirdLayer_le_of_profile_bounds n E (by
    intro d k r hdk hr hr' hd hk
    obtain ⟨hs, he⟩ := sixteenMiddleScalarExponents_le_finite hlo hhi hr hr' hd hk hdk
    constructor
    · change supportedExponent d k r + B + 86 ≤ twoGroupBound n / 4 at hs
      dsimp only [E]
      omega
    · intro hrk
      have h := he hrk
      change exteriorExponent d k r + B + 358 ≤ twoGroupBound n / 4 at h
      dsimp only [E]
      omega)
  have hcard : (n + 1) ^ 2 ≤ 2 ^ B := by
    rw [show B = Nat.clog 2 (n + 1) * 2 by dsimp [B]; omega, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ (E + 1) := hcount
    _ ≤ 2 ^ B * 2 ^ (E + 1) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_middleScalarSixteenThirdLayer_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_middleScalarSixteenThirdLayer_le_finite
