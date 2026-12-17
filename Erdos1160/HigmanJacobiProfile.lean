module

public import Erdos1160.HigmanJacobiTriples
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The number of quotient coefficient families after the normalized Jacobi constraints. -/
theorem card_ker_diagonalJacobi {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker =
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3)) := by
  have h := finrank_ker_diagonalJacobi_add_choose hd hk
  have he : Module.finrank (ZMod 2) (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker =
      k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) := by omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, he]

/-- The Jacobi-compatible coefficient family, its central lifts and the second-layer squares. -/
abbrev DiagonalClassThreeCoefficients {d k r : ℕ} (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker × (Idx d → ZMod 2) × (Fin k → ZMod 2)

/-- Count the normalized coefficient data with central lifts of order two. -/
theorem card_diagonalClassThreeCoefficients {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (DiagonalClassThreeCoefficients (d := d) hk) =
      2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d.choose 3 - (d - r).choose 3)) := by
  change Nat.card ((jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
      ((Idx d → ZMod 2) × (Fin k → ZMod 2))) = _
  rw [Nat.card_prod, Nat.card_prod, card_ker_diagonalJacobi hd hk, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card, card_idx, ← pow_add, ← pow_add]
  have h := finrank_ker_diagonalJacobi_add_choose hd hk
  congr 1
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem consecutive_choose_two_add (a : ℕ) : (a + 1).choose 2 + a.choose 2 = a * a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h₁ : ((a + 1) + 1).choose 2 = (a + 1) + (a + 1).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' (a + 1) 1
    have h₂ : (a + 1).choose 2 = a + a.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' a 1
    have he : (a + 1) * (a + 1) = a * a + a + (a + 1) := by ring
    omega

/-- At least two active rows give a quadratic saving of `(d - 2)^2` bits. -/
theorem sq_sub_two_le_jacobi_saving {d r : ℕ} (h₂ : 2 ≤ r) (hd : r ≤ d) :
    (d - 2) ^ 2 ≤ d.choose 3 - (d - r).choose 3 := by
  have hmon : (d - r).choose 3 ≤ (d - 2).choose 3 :=
    Nat.choose_le_choose 3 (Nat.sub_le_sub_left h₂ d)
  have hexact : (d - 2) ^ 2 = d.choose 3 - (d - 2).choose 3 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (h₂.trans hd)
    have he : (2 + a) - 2 = a := by omega
    rw [he, Nat.add_comm 2 a, show a + 2 = (a + 1) + 1 by omega, pow_two]
    have h₁ : ((a + 1) + 1).choose 3 = (a + 1).choose 2 + (a + 1).choose 3 :=
      Nat.choose_succ_succ' (a + 1) 2
    have h₂' : (a + 1).choose 3 = a.choose 2 + a.choose 3 := Nat.choose_succ_succ' a 2
    have h := consecutive_choose_two_add a
    omega
  exact hexact.le.trans (Nat.sub_le_sub_left hmon _)

/-- The normalized rank-at-least-two data obey a simple quadratic-saving bound. -/
theorem card_diagonalClassThreeCoefficients_le_of_two_le {d k r : ℕ}
    (h₂ : 2 ≤ r) (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (DiagonalClassThreeCoefficients (d := d) hk) ≤
      2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2) := by
  rw [card_diagonalClassThreeCoefficients hd hk]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (sq_sub_two_le_jacobi_saving h₂ hd) _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_diagonalClassThreeCoefficients_le_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_diagonalClassThreeCoefficients_le_of_two_le
