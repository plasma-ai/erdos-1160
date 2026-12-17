module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Finite row budgets for central order-sixteen layers at scalar ranks three through six
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastSupported (d k r : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * d * r -
    (d.descFactorial 3 / 6 - (d - r).descFactorial 3 / 6)

private def fastExterior (d k r : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * r * (d + k) -
    (d.descFactorial 3 / 6 - (d - r).descFactorial 3 / 6) - (d - 1) * (d - 2) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem middleScalarFiniteCertificate :
    ∀ i : Fin 4, ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256,
      i.val + 3 ≤ d.val → d.val + (i.val + 3) + 4 ≤ n.val →
      (fastSupported d.val (n.val - d.val - 4) (i.val + 3) + 2 * Nat.clog 2 (n.val + 1) + 86 ≤
        twoGroupBound n.val / 4) ∧
      (d.val + (i.val + 3) + 5 ≤ n.val →
        fastExterior d.val (n.val - d.val - 4) (i.val + 3) + 2 * Nat.clog 2 (n.val + 1) + 358 ≤
          twoGroupBound n.val / 4) := by
  decide +kernel

/-- The finite table pays for the two layer indices in either chart case.
The first inequality counts actions supported on the normalized columns.
The second counts actions with at least one exterior column. -/
theorem sixteenMiddleScalarExponents_le_finite {n d k r : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hr : 3 ≤ r) (hr' : r ≤ 6)
    (hd : r ≤ d) (hk : r ≤ k) (hdk : d + k + 4 = n) :
    (((k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * d * r - (d.choose 3 - (d - r).choose 3)) +
        2 * Nat.clog 2 (n + 1) + 86 ≤ twoGroupBound n / 4) ∧
    (r < k →
      (((k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * r * (d + k) -
        (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2)) +
          2 * Nat.clog 2 (n + 1) + 358 ≤ twoGroupBound n / 4) := by
  have hd' : d < 256 := by omega
  have hn' : n < 256 := by omega
  let i : Fin 4 := ⟨r - 3, by omega⟩
  have hi : i.val + 3 = r := by dsimp [i]; omega
  have hsum : d + (i.val + 3) + 4 ≤ n := by omega
  have h := middleScalarFiniteCertificate i ⟨n, hn'⟩ hlo ⟨d, hd'⟩ (by simpa [hi] using hd) hsum
  have hk' : n - d - 4 = k := by omega
  have hchoose₃ (a : ℕ) : a.choose 3 = a.descFactorial 3 / 6 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hchoose₂ : (d - 1).choose 2 = (d - 1) * (d - 2) / 2 := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]
  constructor
  · simpa only [fastSupported, hi, hk', hchoose₃] using h.1
  · intro hk''
    have hsum' : d + (i.val + 3) + 5 ≤ n := by omega
    simpa only [fastExterior, hi, hk', hchoose₃, hchoose₂] using h.2 hsum'

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenMiddleScalarExponents_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenMiddleScalarExponents_le_finite
