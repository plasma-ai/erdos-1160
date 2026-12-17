module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Finite row budgets for rank-two charts with an exterior column
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastExteriorExponent (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) -
    (d - 2) ^ 2 - (d - 1) * (d - 2) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exteriorFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 2 ≤ d.val → d.val + 7 ≤ n.val →
      fastExteriorExponent d.val (n.val - d.val - 4) + 2 * Nat.clog 2 (n.val + 1) + 147 ≤
        twoGroupBound n.val / 4 := by
  decide +kernel

/-- Every admissible rank on the 209 finite rows fits with 147 bits of
reserve after the two rank indices. -/
theorem sixteenRankTwoExteriorExponent_le_finite {n d k : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hd : 2 ≤ d) (hk : 3 ≤ k) (hdk : d + k + 4 = n) :
    ((k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) -
      (d - 2) ^ 2 - (d - 1).choose 2) + 2 * Nat.clog 2 (n + 1) + 147 ≤ twoGroupBound n / 4 := by
  have hsum : d + 7 ≤ n := by omega
  have h := exteriorFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd hsum
  have hk' : n - d - 4 = k := by omega
  have hchoose : (d - 1).choose 2 = (d - 1) * (d - 2) / 2 := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]
  simpa only [fastExteriorExponent, hk', hchoose] using h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoExteriorExponent_le_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoExteriorExponent_le_finite
