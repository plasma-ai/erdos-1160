module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-! # Finite budgets for order-32 exterior charts of scalar rank two -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastThirtyTwoRankTwoExteriorExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 8 * (d + k - 2)) -
    (d.descFactorial 3 / 6 - (d - 2).descFactorial 3 / 6) - (d - 1) * (d - 2) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem thirtyTwoExteriorFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 2 ≤ d.val → d.val + 8 ≤ n.val →
      fastThirtyTwoRankTwoExteriorExponent d.val (n.val - d.val - 5) +
        Nat.clog 2 (n.val + 1) + 64 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

/-- The exterior exponents retain 64 bits after the generating-rank index. -/
theorem thirtyTwoRankTwoExteriorExponent_le_finite {n d k : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hdk : d + k + 5 = n) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    ((k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 8 * (d + k - 2)) -
      (d.choose 3 - (d - 2).choose 3) - (d - 1).choose 2) +
        Nat.clog 2 (n + 1) + 64 ≤ twoGroupBound n / 4 := by
  have hsum : d + 8 ≤ n := by omega
  have h := thirtyTwoExteriorFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd hsum
  have hk' : n - d - 5 = k := by omega
  have hchoose₃ (a : ℕ) : a.choose 3 = a.descFactorial 3 / 6 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hchoose₂ : (d - 1).choose 2 = (d - 1) * (d - 2) / 2 := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]
  simpa only [fastThirtyTwoRankTwoExteriorExponent, hk', hchoose₃, hchoose₂] using h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoRankTwoExteriorExponent_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoRankTwoExteriorExponent_le_finite
