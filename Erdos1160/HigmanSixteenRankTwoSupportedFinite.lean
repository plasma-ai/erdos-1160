module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Finite budgets for the supported rank-two order-sixteen charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastDiagonalSaving (d : ℕ) : ℕ :=
  d.descFactorial 3 / 6 - (d - 2).descFactorial 3 / 6

private def fastTail (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * min 8 d - fastDiagonalSaving d -
    (d - min 8 d) * (d - min 8 d - 1) / 2

private def fastTwoColumns (d : ℕ) : ℕ :=
  6 * (d * (d + 1) / 2) + 8 + 6 * d - fastDiagonalSaving d

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem supportedTailFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 2 ≤ d.val → d.val + 7 ≤ n.val →
      fastTail d.val (n.val - d.val - 4) + 2 * Nat.clog 2 (n.val + 1) + 188 ≤
        twoGroupBound n.val / 4 := by
  decide +kernel

private theorem supportedTwoColumnsFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val →
      fastTwoColumns (n.val - 6) + 2 * Nat.clog 2 (n.val + 1) + 188 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

private theorem choose_three_eq_fast (a : ℕ) : a.choose 3 = a.descFactorial 3 / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- Normalizing the alternating tail table leaves at least 188 bits after the
rank and alternating-table indices in all 209 finite rows. -/
theorem sixteenRankTwoSupportedTailExponent_le_finite {n d k : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hd : 2 ≤ d) (hk : 3 ≤ k) (hdk : d + k + 4 = n) :
    ((k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * min 8 d -
      (d.choose 3 - (d - 2).choose 3) - (d - min 8 d).choose 2) +
        2 * Nat.clog 2 (n + 1) + 188 ≤ twoGroupBound n / 4 := by
  have hd' : d + 7 ≤ n := by omega
  have h := supportedTailFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd hd'
  have hk' : n - d - 4 = k := by omega
  simpa only [fastTail, fastDiagonalSaving, hk', choose_three_eq_fast, Nat.choose_two_right] using h

/-- When there are only two lower columns, the supported count already
has the same reserve without fixing an alternating tail table. -/
theorem sixteenRankTwoSupportedTwoColumnsExponent_le_finite {n d : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hdk : d + 2 + 4 = n) :
    (6 * (d * (d + 1) / 2) + 8 + 6 * d - (d.choose 3 - (d - 2).choose 3)) +
      2 * Nat.clog 2 (n + 1) + 188 ≤ twoGroupBound n / 4 := by
  have h := supportedTwoColumnsFiniteCertificate ⟨n, by omega⟩ hlo
  have hd : n - 6 = d := by omega
  simpa only [fastTwoColumns, fastDiagonalSaving, hd, choose_three_eq_fast] using h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoSupportedTailExponent_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoSupportedTailExponent_le_finite

/-- info: 'Erdos1160.Higman.sixteenRankTwoSupportedTwoColumnsExponent_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoSupportedTwoColumnsExponent_le_finite
