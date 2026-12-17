module

public import Erdos1160.HigmanCentralElementaryThirdLayerRankCaps
public import Erdos1160.HigmanCentralElementaryThirdLayerScalarRankCover
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoHighScalar
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Log

/-!
# Finite bounds for the order-32 layer at maximum scalar ranks five through nine
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastCappedThirtyTwoExponent (r d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + 4 * r * (d + k) -
    (d.descFactorial 3 / 6 - (d - r).descFactorial 3 / 6)

private theorem cappedThirtyTwoExponent_eq (r d k : ℕ) :
    centralElementaryThirdLayerRankCappedExponent 4 r d k = fastCappedThirtyTwoExponent r d k := by
  simp only [centralElementaryThirdLayerRankCappedExponent, fastCappedThirtyTwoExponent,
    Nat.choose_eq_descFactorial_div_factorial]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cappedThirtyTwoFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 5 ≤ d.val → d.val + 10 ≤ n.val →
      ∀ r : Fin 5, r.val + 5 ≤ d.val → d.val + (r.val + 5) + 5 ≤ n.val →
        fastCappedThirtyTwoExponent (r.val + 5) d.val (n.val - d.val - 5) +
            2 * Nat.clog 2 (n.val + 1) + 82 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

/-- Every admissible profile at maximum scalar rank five through nine has
82 bits of slack after paying for both finite profile indices. -/
theorem cappedThirtyTwoExponent_le_finite {n d k r : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 5 = n) (hr : 5 ≤ r) (hcap : r ≤ 9) (hd : r ≤ d) (hk : r ≤ k) :
    centralElementaryThirdLayerRankCappedExponent 4 r d k + 2 * Nat.clog 2 (n + 1) + 82 ≤
      twoGroupBound n / 4 := by
  let ni : Fin 256 := ⟨n, by omega⟩
  let di : Fin 256 := ⟨d, by omega⟩
  let ri : Fin 5 := ⟨r - 5, by omega⟩
  have hd₁ : 5 ≤ di.val := hr.trans hd
  have hd₂ : di.val + 10 ≤ ni.val := by change d + 10 ≤ n; omega
  have hr₁ : ri.val + 5 ≤ di.val := by change r - 5 + 5 ≤ d; omega
  have hr₂ : di.val + (ri.val + 5) + 5 ≤ ni.val := by change d + (r - 5 + 5) + 5 ≤ n; omega
  have h := cappedThirtyTwoFiniteCertificate ni hlo di hd₁ hd₂ ri hr₁ hr₂
  change fastCappedThirtyTwoExponent (r - 5 + 5) d (n - d - 5) +
    2 * Nat.clog 2 (n + 1) + 82 ≤ twoGroupBound n / 4 at h
  rwa [Nat.sub_add_cancel hr, show n - d - 5 = k by omega, ← cappedThirtyTwoExponent_eq] at h

/-- The central elementary order-32 family at maximum scalar ranks five
through nine fits the finite table with 82 bits of slack. -/
theorem gWith_thirtyTwoCappedScalarRanksFiveThroughNine_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (fun G => ∃ r, 5 ≤ r ∧ r ≤ 9 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G)
      (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 82) := by
  let B := 2 * Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 82)
  have hE (d k r : ℕ) (hdk : d + k + (4 + 1) = n) (hr : 5 ≤ r) (hcap : r ≤ 9)
      (hd : r ≤ d) (hk : r ≤ k) :
      centralElementaryThirdLayerRankCappedExponent 4 r d k ≤ E := by
    have h := cappedThirtyTwoExponent_le_finite hlo hhi hdk hr hcap hd hk
    dsimp [E, B]
    omega
  have hB : B + 82 ≤ twoGroupBound n / 4 := by
    have h := cappedThirtyTwoExponent_le_finite hlo hhi (d := 5) (k := n - 10) (r := 5)
      (by omega) (by decide) (by decide) (by decide) (by omega)
    dsimp [B]
    omega
  have hcard : (n + 1) ^ 2 ≤ 2 ^ B := by
    rw [show B = Nat.clog 2 (n + 1) * 2 by exact Nat.mul_comm _ _, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ E :=
      gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound n E hE
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

/-- Combining the capped and the free-action charts covers every order-32
pairing with a scalar rank at least five, leaving 81 bits of slack. -/
theorem gWith_thirtyTwoScalarRankAtLeastFive_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 5) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 81) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop := if b then
    fun G => ∃ r, 5 ≤ r ∧ r ≤ 9 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G
    else HasCentralElementaryThirdLayerScalarAtLeast 4 10
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasCentralElementaryThirdLayerScalarAtLeast 4 5) (fun G _ h => by
      rcases centralElementaryThirdLayer_scalarAtLeast_cover (b := 9) h with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
  rw [Fintype.sum_bool] at hsum
  let u := twoGroupBound n / 4
  have hu : 82 ≤ u := by
    have h := cappedThirtyTwoExponent_le_finite hlo hhi (d := 5) (k := n - 10) (r := 5)
      (by omega) (by decide) (by decide) (by decide) (by omega)
    dsimp [u]
    omega
  have hh : 2 ^ (u - 112) ≤ (2 : ℕ) ^ (u - 82) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ _ := hsum.trans (Nat.add_le_add
      (gWith_thirtyTwoCappedScalarRanksFiveThroughNine_le_finite hlo hhi)
      (gWith_highScalarThirtyTwoThirdLayer_le_finite hlo hhi))
    _ ≤ 2 ^ (u - 82) + 2 ^ (u - 82) := Nat.add_le_add_left hh _
    _ = 2 ^ ((u - 82) + 1) := by rw [pow_add, pow_one, Nat.mul_two]
    _ = _ := by
      congr 1
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoCappedScalarRanksFiveThroughNine_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoCappedScalarRanksFiveThroughNine_le_finite

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastFive_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastFive_le_finite
