module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankOneEffective
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite bounds for central elementary rank-one profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastThirtyTwoRankOneExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - 5 * ((d - 1) * (d - 1 - 1) / 2) + 5 * D + 5 * k + 25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem thirtyTwoRankOneFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 1 ≤ d.val → d.val + 10 ≤ n.val →
      fastThirtyTwoRankOneExponent d.val (n.val - d.val - 5) +
          Nat.clog 2 (n.val + 1) + 1157 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

private theorem thirtyTwoRankOneExponent_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 5 = n) (hd : 1 ≤ d) (hk : 5 ≤ k) :
    centralElementaryThirdLayerRankOneExponent 5 d k + Nat.clog 2 (n + 1) + 1157 ≤
      twoGroupBound n / 4 := by
  have h := thirtyTwoRankOneFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 10 ≤ n; omega)
  change fastThirtyTwoRankOneExponent d (n - d - 5) + Nat.clog 2 (n + 1) + 1157 ≤
    twoGroupBound n / 4 at h
  rw [show n - d - 5 = k by omega] at h
  simpa only [centralElementaryThirdLayerRankOneExponent, fastThirtyTwoRankOneExponent,
    Nat.choose_two_right] using h

/-- The rank-one family with a third layer of order 32 leaves 1157 bits
of slack on the finite rows. -/
theorem gWith_centralThirdLayerThirtyTwoRankOne_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerRankOne 4) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 1157) := by
  let B := Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 1157)
  have hE (d k : ℕ) (hdk : d + k + (4 + 1) = n) (hd : 1 ≤ d) (hk : 5 ≤ k) :
      centralElementaryThirdLayerRankOneExponent 5 d k ≤ E := by
    have h := thirtyTwoRankOneExponent_le_finite hlo hhi hdk hd hk
    dsimp [E, B]
    omega
  have hB : B + 1157 ≤ twoGroupBound n / 4 := by
    have h := thirtyTwoRankOneExponent_le_finite hlo hhi (d := 1) (k := n - 6)
      (by omega) (by decide) (by omega)
    dsimp [B]
    omega
  calc
    _ ≤ gWith (fun G => HasCentralElementaryThirdLayerRankOne 4 G ∧ True) (2 ^ n) :=
      gWith_le_of_order_cover fun _ _ h => ⟨h, trivial⟩
    _ ≤ (n + 1) * 2 ^ E :=
      gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound n E (fun _ => True)
        (fun d k hdk hd hk _ => hE d k hdk hd hk)
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankOne_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankOne_le_finite
