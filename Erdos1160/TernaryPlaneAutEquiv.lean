module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

/-- Linear coordinates identify the automorphisms of the elementary abelian
ternary plane with the general linear group in dimension two. -/
noncomputable def ternaryPlaneAutEquiv :
    GL (Fin 2) (ZMod 3) ≃* MulAut (Multiplicative (ZMod 3 × ZMod 3)) := by
  let V := Fin 2 → ZMod 3
  let v : Multiplicative V ≃* Multiplicative (ZMod 3 × ZMod 3) :=
    (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).toAddEquiv.toMultiplicative
  let e : (V ≃ₗ[ZMod 3] V) ≃* MulAut (Multiplicative V) :=
    { toFun := fun f => f.toAddEquiv.toMultiplicative
      invFun := fun f =>
        let g : V ≃+ V := f.toAdditive
        { g with map_smul' := (g.toAddMonoidHom.toZModLinearMap 3).map_smul }
      left_inv := fun f => LinearEquiv.ext fun _ => rfl
      right_inv := fun f => MulEquiv.ext fun _ => rfl
      map_mul' := fun f g => MulEquiv.ext fun _ => rfl }
  exact Matrix.GeneralLinearGroup.toLin.trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).trans (e.trans (MulAut.congr v)))

end Erdos1160
