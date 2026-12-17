module

public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic
public import Erdos1160.TwoGroupTable

import Mathlib.Data.Nat.Log

/-!
# The finite count for the central elementary order-sixteen third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastSixteenRankSevenExponent (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 3 * d * k + 4 * k -
    (d.descFactorial 3 / 6 - (d - 7).descFactorial 3 / 6)

private theorem sixteenRankSevenExponent_eq (d k : ℕ) :
    centralThirdLayerSixteenRankSevenExponent d k = fastSixteenRankSevenExponent d k := by
  simp only [centralThirdLayerSixteenRankSevenExponent, fastSixteenRankSevenExponent,
    Nat.choose_eq_descFactorial_div_factorial]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sixteenRankSevenFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 7 ≤ d.val → d.val + 11 ≤ n.val →
      fastSixteenRankSevenExponent d.val (n.val - d.val - 4) + 2 * Nat.clog 2 (n.val + 1) + 49 ≤
        twoGroupBound n.val / 4 := by
  decide +kernel

/-- Every admissible rank on the 209 finite rows has 49 bits of slack
after paying for both rank choices. -/
theorem sixteenRankSevenExponent_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 4 = n) (hd : 7 ≤ d) (hk : 7 ≤ k) :
    centralThirdLayerSixteenRankSevenExponent d k + 2 * Nat.clog 2 (n + 1) + 49 ≤
      twoGroupBound n / 4 := by
  have h := sixteenRankSevenFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 11 ≤ n; omega)
  change fastSixteenRankSevenExponent d (n - d - 4) + 2 * Nat.clog 2 (n + 1) + 49 ≤
    twoGroupBound n / 4 at h
  rwa [show n - d - 4 = k by omega, ← sixteenRankSevenExponent_eq] at h

/-- On rows 47 through 255, the actual group count fits the quarter-bit
table with 49 bits of slack. -/
theorem gWith_highScalarSixteenThirdLayer_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 49) := by
  let B := Nat.clog 2 (n + 1) * 2
  let E := twoGroupBound n / 4 - (B + 49)
  have hE (d k : ℕ) (hdk : d + k + 4 = n) (hd : 7 ≤ d) (hk : 7 ≤ k) :
      centralThirdLayerSixteenRankSevenExponent d k ≤ E := by
    have h := sixteenRankSevenExponent_le_finite hlo hhi hdk hd hk
    dsimp [E, B]
    omega
  have hB : B + 49 ≤ twoGroupBound n / 4 := by
    have h := sixteenRankSevenExponent_le_finite hlo hhi (d := 7) (k := n - 11)
      (by omega) (by decide) (by omega)
    dsimp [B]
    omega
  have hcard : (n + 1) ^ 2 ≤ 2 ^ B := by
    rw [show B = Nat.clog 2 (n + 1) * 2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ E := gWith_highScalarSixteenThirdLayer_le_of_profile_bound n E hE
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_finite
