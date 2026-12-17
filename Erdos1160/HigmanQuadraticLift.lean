module

public import Erdos1160.HigmanQuadraticAction
public import Erdos1160.HigmanQuadraticCoordinateSpan
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- An invertible change of the binary variables lifts to an invertible linear
map on their universal quadratic coordinates. -/
theorem exists_quadraticCoordinateEquiv {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    ∃ E : (Idx d → ZMod 2) ≃ₗ[ZMod 2] (Idx d → ZMod 2),
      ∀ v, E (quadraticCoordinates v) = quadraticCoordinates (A v) := by
  let D := Fintype.card (Idx d)
  let e : (Idx d → ZMod 2) ≃ₗ[ZMod 2] (Fin D → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin (Idx d)).symm
  let b (p : Idx d) : Fin D → ZMod 2 := e (Pi.single p 1)
  have hb (v : Fin d → ZMod 2) : quad b v = e (quadraticCoordinates v) := by
    rw [← coefficientLinearMap_quadraticCoordinates b v]
    exact congrArg (fun f : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) =>
      f (quadraticCoordinates v)) (coefficientLinearMap_of_single e.toLinearMap)
  let q (a : AddAut (Fin d → ZMod 2)) :=
    (betaBilin b).toQuadraticMap.comp (a.toAddMonoidHom.toZModLinearMap 2)
  let L (a : AddAut (Fin d → ZMod 2)) :=
    e.symm.toLinearMap.comp (coefficientLinearMap (decode (q a)))
  have hL (a : AddAut (Fin d → ZMod 2)) (v : Fin d → ZMod 2) :
      L a (quadraticCoordinates v) = quadraticCoordinates (a v) := by
    dsimp only [L]
    rw [LinearMap.comp_apply, coefficientLinearMap_quadraticCoordinates, quad_decode_quadratic]
    change e.symm (quad b (a v)) = _
    rw [hb, e.symm_apply_apply]
  have hleft : (L A.symm).comp (L A) = LinearMap.id := by
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
    intro v
    simp only [LinearMap.comp_apply, hL, AddEquiv.symm_apply_apply, LinearMap.id_coe, id_eq]
  have hright : (L A).comp (L A.symm) = LinearMap.id := by
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
    intro v
    simp only [LinearMap.comp_apply, hL, AddEquiv.apply_symm_apply, LinearMap.id_coe, id_eq]
  exact ⟨LinearEquiv.ofLinearMap (L A) (L A.symm) hright hleft, hL A⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_quadraticCoordinateEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_quadraticCoordinateEquiv
