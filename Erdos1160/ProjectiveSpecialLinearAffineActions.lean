module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring

/-!
# The two-point stabilizer in projective special linear dimension two
-/

@[expose] public section

open Matrix
open scoped MatrixGroups OnePoint

namespace Erdos1160

/-- A determinant-one linear transformation fixing infinity and zero
acts on the affine line as multiplication by the square of a unit. -/
theorem affine_action_eq_square_of_fix_infinity_zero {F : Type*} [Field F] [DecidableEq F]
    (g : GL (Fin 2) F) (hdet : (g : Matrix (Fin 2) (Fin 2) F).det = 1)
    (hinf : g • (∞ : OnePoint F) = ∞) (hzero : g • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F)) :
    ∃ a : Fˣ, ∀ x : F, g • (x : OnePoint F) = (((a : F) ^ 2 * x : F) : OnePoint F) := by
  have h10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hinf
  have had : g 0 0 * g 1 1 = 1 := by simpa [Matrix.det_fin_two, h10] using hdet
  have ha : g 0 0 ≠ 0 := by intro h; simp [h] at had
  have hd : g 1 1 ≠ 0 := by intro h; simp [h] at had
  have h01 : g 0 1 = 0 := by
    simpa [OnePoint.smul_some_eq_ite, h10, hd] using hzero
  refine ⟨Units.mk0 (g 0 0) ha, fun x => ?_⟩
  rw [OnePoint.smul_some_eq_ite]
  simp only [h10, zero_mul, zero_add, hd, ite_false, h01, add_zero, Units.val_mk0]
  apply congrArg (fun y : F => (y : OnePoint F))
  apply (div_eq_iff hd).mpr
  calc
    g 0 0 * x = (g 0 0 * x) * (g 0 0 * g 1 1) := by rw [had, mul_one]
    _ = _ := by ring

/-- Each square scalar is induced by the determinant-one matrix with
diagonal entries `a` and `a⁻¹`. -/
theorem square_scalar_special_linear_affine_action {F : Type*} [Field F] [DecidableEq F] (a : Fˣ) :
    ∃ A : SL(2, F), (A : GL (Fin 2) F) • (∞ : OnePoint F) = ∞ ∧
      ∀ x : F, (A : GL (Fin 2) F) • (x : OnePoint F) = (((a : F) ^ 2 * x : F) : OnePoint F) := by
  let A := Matrix.SpecialLinearGroup.diag2 (a : F) a.ne_zero
  let g : GL (Fin 2) F := A
  have ha : g 0 0 = (a : F) := by simp [g, A, Matrix.SpecialLinearGroup.diag2_coe]
  have hd : g 1 1 = (a : F)⁻¹ := by simp [g, A, Matrix.SpecialLinearGroup.diag2_coe]
  have hb : g 0 1 = 0 := by simp [g, A, Matrix.SpecialLinearGroup.diag2_coe]
  have hc : g 1 0 = 0 := by simp [g, A, Matrix.SpecialLinearGroup.diag2_coe]
  refine ⟨A, OnePoint.smul_infty_eq_self_iff.mpr hc, fun x => ?_⟩
  change g • (x : OnePoint F) = _
  rw [OnePoint.smul_some_eq_ite]
  simp only [hc, zero_mul, zero_add, hd, inv_ne_zero a.ne_zero, ite_false, ha, hb, add_zero,
    div_inv_eq_mul]
  apply congrArg (fun y : F => (y : OnePoint F))
  ring

end Erdos1160
