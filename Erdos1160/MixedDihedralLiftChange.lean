module

public import Erdos1160.DihedralExtensionCount
import Mathlib.Tactic.Group

@[expose] public section

namespace Erdos1160

open GroupExtension

variable {N N' E : Type} [Group N] [Group N'] [Group E]

/-- Reidentifying the kernel transports conjugation by the same element. -/
theorem changeKernel_conjAct (e : N' ≃* N) (S : GroupExtension N E (DihedralGroup 3))
    (x : E) : (changeKernel e S).conjAct x = MulAut.congr e.symm (S.conjAct x) := by
  ext y
  apply e.injective
  apply S.inl_injective
  change S.inl (e ((changeKernel e S).conjAct x y)) = S.inl (e (e.symm (S.conjAct x (e y))))
  rw [MulEquiv.apply_symm_apply]
  exact ((changeKernel e S).inl_conjAct_comm (e := x) (n := y)).trans S.inl_conjAct_comm.symm

namespace DihedralLifts

/-- The chosen lifts are preserved when the kernel coordinates change. -/
def withKernel {S : GroupExtension N E (DihedralGroup 3)}
    (d : S.DihedralLifts) (e : N' ≃* N) : (changeKernel e S).DihedralLifts :=
  ⟨d.rotation, d.reflection, d.rightHom_rotation, d.rightHom_reflection, d.rotation_cube,
    d.conjugation⟩

variable (S : GroupExtension N E (DihedralGroup 3))

/-- Compose the quotient chart with conjugation by its standard reflection. -/
def reverseRotationExtension : GroupExtension N E (DihedralGroup 3) where
  inl := S.inl
  rightHom := (MulAut.conj (DihedralGroup.sr 0)).toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.ker_comp_of_injective _ _ (MulAut.conj _).injective]
  rightHom_surjective := (MulAut.conj _).surjective.comp S.rightHom_surjective

theorem reverseRotationExtension_conjAct (x : E) :
    (reverseRotationExtension S).conjAct x = S.conjAct x := by
  ext y
  apply S.inl_injective
  exact ((reverseRotationExtension S).inl_conjAct_comm (e := x) (n := y)).trans
    S.inl_conjAct_comm.symm

/-- Reversing the rotation coordinate replaces its lift by the inverse. -/
def reverseRotation (d : S.DihedralLifts) : (reverseRotationExtension S).DihedralLifts where
  rotation := d.rotation⁻¹
  reflection := d.reflection
  rightHom_rotation := by
    change MulAut.conj (.sr 0 : DihedralGroup 3) (S.rightHom d.rotation⁻¹) = .r 1
    simp [d.rightHom_rotation, MulAut.conj_apply]
  rightHom_reflection := by
    change MulAut.conj (.sr 0 : DihedralGroup 3) (S.rightHom d.reflection) = .sr 0
    simp [d.rightHom_reflection, MulAut.conj_apply]
  rotation_cube := by rw [inv_pow, d.rotation_cube, inv_one]
  conjugation := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv d.conjugation

theorem reverseRotation_conjAct (d : S.DihedralLifts) :
    (reverseRotationExtension S).conjAct (reverseRotation S d).rotation =
      (S.conjAct d.rotation)⁻¹ := by
  change (reverseRotationExtension S).conjAct d.rotation⁻¹ = _
  rw [reverseRotationExtension_conjAct, map_inv]

end DihedralLifts

end Erdos1160
