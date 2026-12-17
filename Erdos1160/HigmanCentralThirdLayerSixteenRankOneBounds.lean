module

public import Erdos1160.HigmanCentralThirdLayerSixteenRankOneEffective

import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite bounds for the order-sixteen rank-one third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastSixteenRankOneExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - 4 * ((d - 1) * (d - 1 - 1) / 2) + 4 * D + 4 * k + 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sixteenRankOneFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 1 ≤ d.val → d.val + 8 ≤ n.val →
      fastSixteenRankOneExponent d.val (n.val - d.val - 4) + 57 ≤
        twoGroupBound n.val / 4 := by
  decide +kernel

private theorem sixteenRankOneExponent_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 4 = n) (hd : 1 ≤ d) (hk : 4 ≤ k) :
    centralThirdLayerSixteenRankOneExponent d k + 57 ≤ twoGroupBound n / 4 := by
  have h := sixteenRankOneFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 8 ≤ n; omega)
  change fastSixteenRankOneExponent d (n - d - 4) + 57 ≤ twoGroupBound n / 4 at h
  rw [show n - d - 4 = k by omega] at h
  simpa only [centralThirdLayerSixteenRankOneExponent, fastSixteenRankOneExponent,
    Nat.choose_two_right] using h

/-- On rows 47 through 255, the rank-one order-sixteen family fits the quarter-bit
table with 49 bits of slack. -/
theorem gWith_centralThirdLayerSixteenRankOne_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 49) := by
  let E := twoGroupBound n / 4 - 57
  have hE (d k : ℕ) (hdk : d + k + 4 = n) (hd : 1 ≤ d) (hk : 4 ≤ k) :
      centralThirdLayerSixteenRankOneExponent d k ≤ E := by
    have h := sixteenRankOneExponent_le_finite hlo hhi hdk hd hk
    dsimp [E]
    omega
  have hB : 57 ≤ twoGroupBound n / 4 := by
    have h := sixteenRankOneExponent_le_finite hlo hhi (d := 1) (k := n - 5)
      (by omega) (by decide) (by omega)
    omega
  calc
    _ ≤ (n + 1) * 2 ^ E := gWith_centralThirdLayerSixteenRankOne_le_of_profile_bound n E hE
    _ ≤ 2 ^ 8 * 2 ^ E := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (8 + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_finite
