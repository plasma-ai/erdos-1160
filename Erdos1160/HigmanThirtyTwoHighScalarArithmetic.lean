module

public import Erdos1160.Hypotheses
public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

import all Erdos1160.HigmanChooseThreeCast
import Erdos1160.HigmanJacobiTriples
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rank-ten Jacobi saving for the elementary third layer of order 32
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The exponent for five third-layer coordinates with ten active rows
in the first scalar action and four unrestricted scalar actions. -/
def thirtyTwoRankTenExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k -
    (d.choose 3 - (d - 10).choose 3)

private def fastThirtyTwoRankTenExponent (d k : ℕ) : ℕ :=
  (k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k -
    (d.descFactorial 3 / 6 - (d - 10).descFactorial 3 / 6)

private theorem thirtyTwoRankTenExponent_eq (d k : ℕ) :
    thirtyTwoRankTenExponent d k = fastThirtyTwoRankTenExponent d k := by
  simp only [thirtyTwoRankTenExponent, fastThirtyTwoRankTenExponent,
    Nat.choose_eq_descFactorial_div_factorial]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem thirtyTwoRankTenFiniteCertificate :
    ∀ n : Fin 256, 47 ≤ n.val → ∀ d : Fin 256, 10 ≤ d.val → d.val + 15 ≤ n.val →
      fastThirtyTwoRankTenExponent d.val (n.val - d.val - 5) +
          2 * Nat.clog 2 (n.val + 1) + 112 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

/-- Every admissible pair of ranks in the finite table has 112 bits of
slack after paying for both rank choices. -/
theorem thirtyTwoRankTenExponent_le_finite {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (hdk : d + k + 5 = n) (hd : 10 ≤ d) (hk : 10 ≤ k) :
    thirtyTwoRankTenExponent d k + 2 * Nat.clog 2 (n + 1) + 112 ≤ twoGroupBound n / 4 := by
  have h := thirtyTwoRankTenFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, by omega⟩ hd
    (by change d + 15 ≤ n; omega)
  change fastThirtyTwoRankTenExponent d (n - d - 5) +
    2 * Nat.clog 2 (n + 1) + 112 ≤ twoGroupBound n / 4 at h
  rwa [show n - d - 5 = k by omega, ← thirtyTwoRankTenExponent_eq] at h

private theorem cast_jacobi_saving_ten {d : ℕ} (hd : 10 ≤ d) :
    (↑(d.choose 3 - (d - 10).choose 3 : ℕ) : ℝ) =
      5 * (d : ℝ) ^ 2 - 60 * (d : ℝ) + 220 := by
  rw [Nat.cast_sub (Nat.choose_le_choose 3 (Nat.sub_le _ _)),
    cast_choose_three, cast_choose_three, Nat.cast_sub hd, Nat.cast_ofNat]
  ring

private theorem order_thirty_two_high_quadratic_saving {n d : ℝ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) + 4 * d * (n - d - 5) + 5 * (n - d - 5) -
      (5 * d ^ 2 - 60 * d + 220) ≤
        2 * n ^ 3 / 27 - 11 * n ^ 2 / 9 + 1027 * n / 8 - 8085 / 38 := by
  let u := d - 2 * n / 3
  have h₁ := mul_nonneg hd (sq_nonneg u)
  have h₂ := mul_nonneg hn (sq_nonneg (u + 49 / 2))
  have h₃ := sq_nonneg (u - 35 / 19)
  dsimp only [u] at h₁ h₂ h₃
  nlinarith only [h₁, h₂, h₃]

/-- Ten active rows pay for four unrestricted action arrays and the
effective rank-sum allowance for the elementary third layer of order 32. -/
theorem thirtyTwoRankTenExponent_le_effective {n d k : ℕ}
    (hn : 132 ≤ n) (hd : 10 ≤ d) (hk : 10 ≤ k) (hdk : d + k + 5 = n) :
    (thirtyTwoRankTenExponent d k : ℝ) ≤
      higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10) := by
  have hdim := finrank_ker_diagonalJacobi_add_choose hd hk
  have hs₁ : d.choose 3 - (d - 10).choose 3 ≤ k * (d * (d + 1) / 2) := by omega
  have hs₂ : k * (d * (d + 1) / 2) ≤
      (k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k := by
    rw [Nat.add_mul]
    omega
  unfold thirtyTwoRankTenExponent
  rw [Nat.cast_sub (hs₁.trans hs₂)]
  have hdiv : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
  push_cast
  rw [Nat.cast_div_charZero hdiv, cast_jacobi_saving_ten hd]
  push_cast
  have hk' : (k : ℝ) = (n : ℝ) - d - 5 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hdk
    push_cast at h
    linarith only [h]
  rw [hk']
  have h := order_thirty_two_high_quadratic_saving (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ d by positivity)
  have hn' : (132 : ℝ) ≤ n := by exact_mod_cast hn
  have hmargin := mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h, hn', hmargin]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoRankTenExponent_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoRankTenExponent_le_finite

/-- info: 'Erdos1160.Higman.thirtyTwoRankTenExponent_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoRankTenExponent_le_effective
