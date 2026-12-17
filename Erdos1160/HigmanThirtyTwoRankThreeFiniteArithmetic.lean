module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Finite arithmetic for the order-32 layer at maximum scalar rank three
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastRankThreeDiagonalSaving (d : ℕ) : ℕ :=
  d.descFactorial 3 / 6 - (d - 3).descFactorial 3 / 6

private def fastRankThreeSupportedExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + (9 * d + 3 * min 6 d) - fastRankThreeDiagonalSaving d

private def fastRankThreeExteriorExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 12 * (d + k - 3)) -
    fastRankThreeDiagonalSaving d - (d - 1) * (d - 2) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rankThreeThirtyTwoFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 3 ≤ d.val → d.val + 8 ≤ n.val →
      (fastRankThreeSupportedExponent d.val (n.val - d.val - 5) +
        Nat.clog 2 (n.val + 1) + 65 ≤ twoGroupBound n.val / 4) ∧
      (fastRankThreeExteriorExponent d.val (n.val - d.val - 5) +
        Nat.clog 2 (n.val + 1) + 254 ≤ twoGroupBound n.val / 4) := by
  decide +kernel

/-- The finite generating-rank index leaves 65 bits for the supported
case and 254 bits for the exterior case. -/
theorem rankThreeThirtyTwoExponents_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 5 = n) (hd : 3 ≤ d) (hk : 3 ≤ k) :
    (((k + 5) * (d * (d + 1) / 2) + 5 * k + (9 * d + 3 * min 6 d) -
      (d.choose 3 - (d - 3).choose 3)) + Nat.clog 2 (n + 1) + 65 ≤ twoGroupBound n / 4) ∧
    (((k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 12 * (d + k - 3)) -
      (d.choose 3 - (d - 3).choose 3) - (d - 1).choose 2) +
      Nat.clog 2 (n + 1) + 254 ≤ twoGroupBound n / 4) := by
  have hsum : d + 8 ≤ n := by omega
  have h := rankThreeThirtyTwoFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd hsum
  have hk' : n - d - 5 = k := by omega
  have hchoose₃ (a : ℕ) : a.choose 3 = a.descFactorial 3 / 6 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hchoose₂ : (d - 1).choose 2 = (d - 1) * (d - 2) / 2 := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]
  constructor
  · simpa only [fastRankThreeSupportedExponent, fastRankThreeDiagonalSaving, hk', hchoose₃] using h.1
  · simpa only [fastRankThreeExteriorExponent, fastRankThreeDiagonalSaving, hk', hchoose₃, hchoose₂] using h.2

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankThreeThirtyTwoExponents_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankThreeThirtyTwoExponents_le_finite
