module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-! # Finite budgets for the order-32 supported rank-two charts -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def fastDiagonalSaving (d : ℕ) : ℕ :=
  d.descFactorial 3 / 6 - (d - 2).descFactorial 3 / 6

private def fastTail (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 5 * k + 8 * min 10 d - fastDiagonalSaving d -
    (d - min 10 d) * (d - min 10 d - 1) / 2

private def fastTwoColumns (d : ℕ) : ℕ :=
  7 * (d * (d + 1) / 2) + 10 + 8 * d - fastDiagonalSaving d

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem supportedTailFiniteCertificate :
    ∀ i : Fin 209, let n := i.val + 47
      ∀ j : Fin (n - 9), let d := j.val + 2
        fastTail d (n - d - 5) + 2 * Nat.clog 2 (n + 1) + 106 ≤ twoGroupBound n / 4 := by
  decide +kernel

private theorem supportedTwoColumnsFiniteCertificate :
    ∀ i : Fin 209, let n := i.val + 47
      fastTwoColumns (n - 7) + 2 * Nat.clog 2 (n + 1) + 106 ≤ twoGroupBound n / 4 := by
  decide +kernel

private theorem choose_three_eq_fast (a : ℕ) : a.choose 3 = a.descFactorial 3 / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- The supported tail chart leaves 106 bits after both profile indices on all finite rows. -/
theorem thirtyTwoRankTwoSupportedTailExponent_le_finite {n d k : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hd : 2 ≤ d) (hk : 3 ≤ k) (hdk : d + k + 5 = n) :
    ((k + 5) * (d * (d + 1) / 2) + 5 * k + 8 * min 10 d -
      (d.choose 3 - (d - 2).choose 3) - (d - min 10 d).choose 2) +
        2 * Nat.clog 2 (n + 1) + 106 ≤ twoGroupBound n / 4 := by
  let i : Fin 209 := ⟨n - 47, by omega⟩
  have hin : i.val + 47 = n := by dsimp only [i]; omega
  let j : Fin (i.val + 47 - 9) := ⟨d - 2, by rw [hin]; omega⟩
  have hjd : j.val + 2 = d := by dsimp only [j]; omega
  have h := supportedTailFiniteCertificate i j
  dsimp only at h
  rw [hjd, hin, show n - d - 5 = k by omega] at h
  simpa only [fastTail, fastDiagonalSaving, choose_three_eq_fast, Nat.choose_two_right] using h

/-- The two-column chart uses the same finite allowance. -/
theorem thirtyTwoRankTwoSupportedTwoColumnsExponent_le_finite {n d : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) (hdk : d + 2 + 5 = n) :
    (7 * (d * (d + 1) / 2) + 10 + 8 * d - (d.choose 3 - (d - 2).choose 3)) +
      2 * Nat.clog 2 (n + 1) + 106 ≤ twoGroupBound n / 4 := by
  let i : Fin 209 := ⟨n - 47, by omega⟩
  have hin : i.val + 47 = n := by dsimp only [i]; omega
  have h := supportedTwoColumnsFiniteCertificate i
  dsimp only at h
  rw [hin, show n - 7 = d by omega] at h
  simpa only [fastTwoColumns, fastDiagonalSaving, choose_three_eq_fast] using h

end Erdos1160.Higman
