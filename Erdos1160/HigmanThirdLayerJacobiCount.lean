module

public import Erdos1160.HigmanJacobiProfile
public import Erdos1160.HigmanThirdLayerChart

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The relator data for a diagonal pairing, subject to the Jacobi equations. -/
def DiagonalJacobiRelators {d k r : ℕ} (hk : r ≤ k) (c : ThirdLayerRelatorData d k) : Prop :=
  c.action = (fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0

/-- The groups that admit a chart with the indicated diagonal pairing. -/
def HasDiagonalJacobiChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : ThirdLayerRelatorData d k, DiagonalJacobiRelators hk c ∧ Nonempty (ThirdLayerChart c G)

/-- The Jacobi count bounds the number of group classes for each rank at least two. -/
theorem gWith_diagonalJacobiChart_le {d k r : ℕ} (h₂ : 2 ≤ r) (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalJacobiChart d hk) (2 ^ ((k + 1) + d)) ≤
      2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2) := by
  let X := {c : ThirdLayerRelatorData d k // DiagonalJacobiRelators hk c}
  let e (c : X) : DiagonalClassThreeCoefficients (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.2⟩, (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : DiagonalClassThreeCoefficients (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : DiagonalClassThreeCoefficients (d := d) hk => c.2.1) hab
    have hlow := congrArg (fun c : DiagonalClassThreeCoefficients (d := d) hk => c.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha := a.property.1.trans b.property.1.symm
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  calc
    _ ≤ Nat.card X := gWith_thirdLayerChart_le (DiagonalJacobiRelators hk)
    _ ≤ Nat.card (DiagonalClassThreeCoefficients (d := d) hk) :=
      Nat.card_le_card_of_injective e he
    _ ≤ _ := card_diagonalClassThreeCoefficients_le_of_two_le h₂ hd hk

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalJacobiChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalJacobiChart_le
