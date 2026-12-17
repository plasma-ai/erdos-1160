module

public import Erdos1160.HigmanBurnside
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

/-- The additive automorphism group of the binary coordinate space has the exact general
linear group order. -/
theorem card_addAut_eq_glCard (n : ℕ) : Nat.card (AddAut (Fin n → ZMod 2)) = glCard n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin n → ZMod 2
  let e : AddAut V ≃ (V ≃ₗ[ZMod 2] V) :=
    { toFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
      invFun := LinearEquiv.toAddEquiv
      left_inv := fun f => AddEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl }
  let m : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) ≃* (V ≃ₗ[ZMod 2] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  calc
    Nat.card (AddAut V) = Nat.card (V ≃ₗ[ZMod 2] V) := Nat.card_congr e
    _ = Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) := Nat.card_congr m.toEquiv.symm
    _ = glCard n := by rw [Matrix.card_GL_field (𝔽 := ZMod 2), ZMod.card, glCard]

/-- The source and target coordinate changes have independent exact orders. -/
theorem card_binaryCoordinateChange (d k : ℕ) :
    Nat.card (BinaryCoordinateChange d k) = glCard d * glCard k := by
  change Nat.card (AddAut (Fin d → ZMod 2) × AddAut (Fin k → ZMod 2)) = _
  rw [Nat.card_prod, card_addAut_eq_glCard, card_addAut_eq_glCard]

open Classical in
/-- The fixed-family sum divided by the exact product of the two general linear group
orders counts the isomorphism classes represented by the spanning coefficients. -/
theorem spanning_classes_mul_glCard_eq_sum_fixedBy (d k : ℕ) [Fintype (BinaryCoordinateChange d k)] :
    #((spanning d k).image (hclass d k)) * (glCard d * glCard k) =
      ∑ g : BinaryCoordinateChange d k, Nat.card (MulAction.fixedBy (SpanningFamily d k) g) := by
  rw [← card_binaryCoordinateChange, spanning_classes_mul_card_eq_sum_fixedBy]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanning_classes_mul_glCard_eq_sum_fixedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanning_classes_mul_glCard_eq_sum_fixedBy
