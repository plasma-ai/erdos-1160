module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Finite arithmetic for the order-32 layer at maximum scalar rank four
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastRankFourThirtyTwoExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + (18 + 16 * (d + k - 4)) -
    (d.descFactorial 3 / 6 - (d - 4).descFactorial 3 / 6)

private theorem rankFourThirtyTwoExponent_eq (d k : ℕ) :
    (k + 5) * (d * (d + 1) / 2) + 5 * k + (18 + 16 * (d + k - 4)) -
      (d.choose 3 - (d - 4).choose 3) = fastRankFourThirtyTwoExponent d k := by
  simp only [fastRankFourThirtyTwoExponent, Nat.choose_eq_descFactorial_div_factorial]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rankFourThirtyTwoFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 4 ≤ d.val → d.val + 9 ≤ n.val →
      fastRankFourThirtyTwoExponent d.val (n.val - d.val - 5) +
        Nat.clog 2 (n.val + 1) + 30 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

/-- Every admissible rank-four profile has 30 bits of slack after paying
for the finite generating-rank index. -/
theorem rankFourThirtyTwoExponent_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 5 = n) (hd : 4 ≤ d) (hk : 4 ≤ k) :
    ((k + 5) * (d * (d + 1) / 2) + 5 * k + (18 + 16 * (d + k - 4)) -
      (d.choose 3 - (d - 4).choose 3)) + Nat.clog 2 (n + 1) + 30 ≤ twoGroupBound n / 4 := by
  have h := rankFourThirtyTwoFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 9 ≤ n; omega)
  change fastRankFourThirtyTwoExponent d (n - d - 5) + Nat.clog 2 (n + 1) + 30 ≤
    twoGroupBound n / 4 at h
  rwa [show n - d - 5 = k by omega, ← rankFourThirtyTwoExponent_eq] at h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankFourThirtyTwoExponent_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankFourThirtyTwoExponent_le_finite
