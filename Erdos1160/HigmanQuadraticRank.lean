module

public import Erdos1160.HigmanInvariantKernelCount
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d : ℕ}

/-- Restriction to the diagonal coordinates. -/
def quadraticDiagonal (d : ℕ) : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i => ⟨(i, i), le_rfl⟩)

@[simp]
theorem quadraticDiagonal_coordinates (v : Fin d → ZMod 2) :
    quadraticDiagonal d (quadraticCoordinates v) = v := by
  ext i
  change v i * v i = v i
  exact (by decide : ∀ x : ZMod 2, x * x = x) (v i)

theorem quadraticDiagonal_comp_equiv (A : AddAut (Fin d → ZMod 2)) :
    (quadraticDiagonal d).comp (quadraticCoordinateEquiv A).toLinearMap =
      (A.toAddMonoidHom.toZModLinearMap 2).comp (quadraticDiagonal d) := by
  apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
  intro v
  change quadraticDiagonal d (quadraticCoordinateEquiv A (quadraticCoordinates v)) =
    A (quadraticDiagonal d (quadraticCoordinates v))
  simp only [quadraticCoordinateEquiv_apply, quadraticDiagonal_coordinates]

/-- The quadratic coordinate action is faithful. -/
theorem quadraticCoordinateEquiv_eq_one_iff (A : AddAut (Fin d → ZMod 2)) :
    quadraticCoordinateEquiv A = 1 ↔ A = AddEquiv.refl _ := by
  constructor
  · intro h
    apply AddEquiv.ext
    intro v
    change A v = v
    have hv := quadraticCoordinateEquiv_apply A v
    rw [h] at hv
    change quadraticCoordinates v = quadraticCoordinates (A v) at hv
    simpa only [quadraticDiagonal_coordinates] using congrArg (quadraticDiagonal d) hv.symm
  · rintro rfl
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
    intro v
    exact quadraticCoordinateEquiv_apply (AddEquiv.refl _) v

/-- Taking the quadratic lift cannot decrease the rank of the difference from identity. -/
theorem finrank_range_sub_id_le_quadratic (A : AddAut (Fin d → ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id)) ≤
      Module.finrank (ZMod 2) (LinearMap.range
        ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id)) := by
  let P := quadraticDiagonal d
  let f := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  let D := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
  have hs : Function.Surjective P := fun v => ⟨quadraticCoordinates v,
    quadraticDiagonal_coordinates v⟩
  have h : P.comp D = f.comp P := by
    dsimp only [P, f, D]
    rw [LinearMap.comp_sub, LinearMap.sub_comp, quadraticDiagonal_comp_equiv,
      LinearMap.comp_id, LinearMap.id_comp]
  change Module.finrank (ZMod 2) (LinearMap.range f) ≤
    Module.finrank (ZMod 2) (LinearMap.range D)
  rw [← LinearMap.range_comp_of_range_eq_top f (LinearMap.range_eq_top.mpr hs), ← h,
    LinearMap.range_comp]
  exact Submodule.finrank_map_le P (LinearMap.range D)

/-- Every nonidentity source change has positive rank on the quadratic coordinate space. -/
theorem quadratic_finrank_range_sub_id_pos (A : AddAut (Fin d → ZMod 2)) (hA : A ≠ AddEquiv.refl _) :
    0 < Module.finrank (ZMod 2) (LinearMap.range
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id)) := by
  set f := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  have hf : f ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    apply hA
    apply AddEquiv.ext
    intro v
    exact DFunLike.congr_fun h v
  have hp : 0 < Module.finrank (ZMod 2) (LinearMap.range f) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
    exact hf
  exact lt_of_lt_of_le hp (finrank_range_sub_id_le_quadratic A)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadraticCoordinateEquiv_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.Higman.quadraticCoordinateEquiv_eq_one_iff

/-- info: 'Erdos1160.Higman.finrank_range_sub_id_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.Higman.finrank_range_sub_id_le_quadratic

/-- info: 'Erdos1160.Higman.quadratic_finrank_range_sub_id_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.Higman.quadratic_finrank_range_sub_id_pos
