module

public import Erdos1160.HigmanCyclicRankOneStrict
public import Erdos1160.HigmanJacobiRankTwoStrict

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The diagonal rank-two action and its Jacobi constraint, with one
binary coefficient coordinate zero on strict pairs. -/
def CyclicRankTwoStrictRelators {d k : ℕ} (hk : 2 ≤ k) (j : Fin k)
    (c : CyclicThirdLayerRelatorData d k) : Prop :=
  (∀ i l, c.action i l = diagonalCommutatorPairing hk i (Pi.single l 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0 ∧
    ∀ p : Idx d, p.val.1 < p.val.2 → (c.coeff p).1 j = 0

/-- Groups admitting a cyclic third-layer chart with these rank-two constraints. -/
def HasCyclicRankTwoStrictChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (j : Fin k)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CyclicThirdLayerRelatorData d k,
    CyclicRankTwoStrictRelators hk j c ∧ Nonempty (CyclicThirdLayerChart c G)

private theorem sq_sub_two_le_activeSaving (d : ℕ) :
    (d - 2) ^ 2 ≤ d.choose 2 + (d - 1).choose 2 := by
  have hchoose : (d - 1).choose 2 * 2 = (d - 1) * (d - 2) := by
    simpa only [Nat.choose_one_right, show d - 1 - 1 = d - 2 by omega] using
      Nat.choose_succ_right_eq (d - 1) 1
  calc
    _ ≤ (d - 1) * (d - 2) := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = (d - 1).choose 2 + (d - 1).choose 2 := by rw [← hchoose, Nat.mul_two]
    _ ≤ _ := Nat.add_le_add_right (Nat.choose_le_choose 2 (by omega)) _

/-- Both normal forms for the zero strict coordinate give the uniform
quadratic saving in the cyclic chart count. -/
theorem gWith_cyclicRankTwoStrictChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (j : Fin k) (hj : j.val = 0 ∨ j.val = 2) :
    gWith (HasCyclicRankTwoStrictChart d hk j) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  let D := d * (d + 1) / 2
  let a₀ (i : Fin d) (l : Fin k) : ZMod 2 :=
    diagonalCommutatorPairing hk i (Pi.single l 1)
  let B (b : Idx d → Fin k → ZMod 2) : Prop :=
    jacobiCoefficientMap (diagonalCommutatorPairing hk) b = 0 ∧
      ∀ p : Idx d, p.val.1 < p.val.2 → b p j = 0
  let T := {a : Fin d → Fin k → ZMod 2 // ∀ i l, a i l = a₀ i l}
  let : Nonempty T := ⟨⟨a₀, fun _ _ => rfl⟩⟩
  let : Subsingleton T := ⟨fun a b => Subtype.ext
    (funext fun i => funext fun l => (a.property i l).trans (b.property i l).symm)⟩
  have hsave := sq_sub_two_le_jacobi_saving le_rfl hd
  have hbudget : (d - 2) ^ 2 ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose hd hk
    dsimp only [D]
    omega
  have hcoeff : Nat.card (DiagonalRankTwoStrictCoefficients d hk j) ≤
      2 ^ (k * D - (d - 2) ^ 2) := by
    rcases hj with hj | hj
    · have he : j = (⟨0, by omega⟩ : Fin k) := Fin.ext hj
      rw [he]
      refine (card_diagonalRankTwoCoefficients_zeroStrict_active_le hd hk).trans
        (Nat.pow_le_pow_right (by decide) ?_)
      change D * k - (d.choose 2 + (d - 1).choose 2) ≤ k * D - (d - 2) ^ 2
      rw [Nat.mul_comm D k]
      exact Nat.sub_le_sub_left (sq_sub_two_le_activeSaving d) _
    · refine (card_diagonalRankTwoCoefficients_zeroStrict_independent_le hd hk j (by omega)).trans
        (Nat.pow_le_pow_right (by decide) ?_)
      change D * k - (d.choose 2 + (d.choose 3 - (d - 2).choose 3)) ≤ k * D - (d - 2) ^ 2
      rw [Nat.mul_comm D k]
      exact Nat.sub_le_sub_left (hsave.trans (Nat.le_add_left _ _)) _
  refine (gWith_cyclicThirdLayerChart_le (CyclicRankTwoStrictRelators hk j)).trans ?_
  change Nat.card {c : CyclicThirdLayerRelatorData d k //
    (∀ i l, c.action i l = a₀ i l) ∧ B (fun p => (c.coeff p).1)} ≤ _
  rw [card_cyclicThirdLayerRestrictedRelators B (fun a => ∀ i l, a i l = a₀ i l)]
  change Nat.card (DiagonalRankTwoStrictCoefficients d hk j) *
    (2 ^ (2 * D + 2 * k) * Nat.card T) ≤ _
  rw [show Nat.card T = 1 from Nat.card_unique, mul_one]
  calc
    _ ≤ 2 ^ (k * D - (d - 2) ^ 2) * 2 ^ (2 * D + 2 * k) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := by
      rw [← pow_add]
      congr 1
      change k * D - (d - 2) ^ 2 + (2 * D + 2 * k) =
        (k + 2) * D + 2 * k - (d - 2) ^ 2
      rw [Nat.add_mul]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_cyclicRankTwoStrictChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_cyclicRankTwoStrictChart_le
