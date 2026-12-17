module

public import Erdos1160.HigmanQuadraticRank
import Mathlib.Algebra.Group.Conj

/-!
# Conjugacy of quadratic coordinate changes

The quadratic action transports composition. Consequently the rank of the
displacement is constant on source conjugacy classes. An involution has
square-zero displacement.
-/

@[expose] public section

namespace Erdos1160.Higman

/-- The quadratic lift as a homomorphism of coordinate-change groups. -/
noncomputable def quadraticCoordinateAction (d : ℕ) :
    Multiplicative (AddAut (Fin d → ZMod 2)) →*
      ((Idx d → ZMod 2) ≃ₗ[ZMod 2] (Idx d → ZMod 2)) where
  toFun A := quadraticCoordinateEquiv A.toAdd
  map_one' := (quadraticCoordinateEquiv_eq_one_iff _).mpr rfl
  map_mul' := by
    intro A B
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
    intro v
    change quadraticCoordinateEquiv (A * B).toAdd (quadraticCoordinates v) =
      quadraticCoordinateEquiv A.toAdd (quadraticCoordinateEquiv B.toAdd (quadraticCoordinates v))
    simp only [quadraticCoordinateEquiv_apply]
    rfl

/-- The quadratic displacement ranks of conjugate source changes agree. -/
theorem quadratic_displacement_rank_eq_of_isConj {d : ℕ}
    {A B : AddAut (Fin d → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd B)) :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range =
      Module.finrank (ZMod 2) ((quadraticCoordinateEquiv B).toLinearMap - LinearMap.id).range := by
  obtain ⟨C, hC⟩ := h
  let E := quadraticCoordinateEquiv (C : Multiplicative (AddAut (Fin d → ZMod 2))).toAdd
  let D := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
  let D' := (quadraticCoordinateEquiv B).toLinearMap - LinearMap.id
  have hE : E * quadraticCoordinateEquiv A = quadraticCoordinateEquiv B * E := by
    have hprod := congrArg (quadraticCoordinateAction d) hC.eq
    simp only [map_mul] at hprod
    exact hprod
  have hcomp : E.toLinearMap.comp D = D'.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    change E (quadraticCoordinateEquiv A x - x) = quadraticCoordinateEquiv B (E x) - E x
    rw [map_sub]
    exact congrArg (fun L => L x - E x) hE
  have hmap : D.range.map E.toLinearMap = D'.range := by
    rw [← LinearMap.range_comp, hcomp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr E.surjective)]
  change Module.finrank (ZMod 2) D.range = Module.finrank (ZMod 2) D'.range
  rw [← hmap, E.finrank_map_eq]

/-- Subtracting the identity from a binary involution gives a square-zero map. -/
theorem quadratic_displacement_comp_self_eq_zero {d : ℕ}
    {A : AddAut (Fin d → ZMod 2)} (h : Multiplicative.ofAdd A ^ 2 = 1) :
    let D := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    D.comp D = 0 := by
  let E := quadraticCoordinateEquiv A
  have hE : E ^ 2 = 1 := by
    change (quadraticCoordinateAction d (Multiplicative.ofAdd A)) ^ 2 = 1
    rw [← map_pow, h, map_one]
  apply LinearMap.ext
  intro x
  change E (E x - x) - (E x - x) = 0
  rw [map_sub]
  have hxx : E (E x) = x := by
    rw [← LinearEquiv.mul_apply, ← pow_two, hE]
    rfl
  rw [hxx]
  funext i
  exact (by decide : ∀ a b : ZMod 2, a - b - (b - a) = 0) (x i) (E x i)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadratic_displacement_rank_eq_of_isConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadratic_displacement_rank_eq_of_isConj

/-- info: 'Erdos1160.Higman.quadratic_displacement_comp_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadratic_displacement_comp_self_eq_zero
