module

public import Erdos1160.HigmanJacobiProfile

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The coefficient data for a central third layer of dimension two, with the first
commutator coordinate normalized to the diagonal pairing. -/
abbrev CentralThirdLayerTwoScalarCoefficients {d k r : ℕ} (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2) × (Fin d → Fin k → ZMod 2)

/-- Count the coefficient data by separating the Jacobi kernel and the free coordinates. -/
theorem card_centralThirdLayerTwoScalarCoefficients {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (CentralThirdLayerTwoScalarCoefficients (d := d) hk) =
      2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - r).choose 3)) := by
  unfold CentralThirdLayerTwoScalarCoefficients
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Idx d), card_idx, card_ker_diagonalJacobi hd hk,
    ← pow_mul, ← pow_add]
  have h := finrank_ker_diagonalJacobi_add_choose hd hk
  congr 1
  rw [Nat.add_mul, Nat.mul_comm k d]
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_centralThirdLayerTwoScalarCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_centralThirdLayerTwoScalarCoefficients
