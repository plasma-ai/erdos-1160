module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A binary map with image of dimension at least two has two distinct nonzero coordinate maps. -/
theorem exists_distinct_nonzero_binary_coordinate_maps {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] {t : ℕ}
    (B : W →ₗ[ZMod 2] (Fin t → ZMod 2)) (hB : 2 ≤ Module.finrank (ZMod 2) B.range) :
    ∃ i j : Fin t, (LinearMap.proj i).comp B ≠ 0 ∧ (LinearMap.proj j).comp B ≠ 0 ∧
      (LinearMap.proj i).comp B ≠ (LinearMap.proj j).comp B := by
  classical
  let row (i : Fin t) : W →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp B
  change ∃ i j, row i ≠ 0 ∧ row j ≠ 0 ∧ row i ≠ row j
  obtain ⟨i, hi⟩ : ∃ i, row i ≠ 0 := by
    by_contra! hz
    have hzero : B = 0 := by
      apply LinearMap.ext
      intro w
      funext j
      exact congrArg (fun f : W →ₗ[ZMod 2] ZMod 2 => f w) (hz j)
    have hzeroRank : Module.finrank (ZMod 2) B.range = 0 := by
      rw [hzero, LinearMap.range_zero, finrank_bot]
    omega
  by_contra h
  have hrow (j : Fin t) (hj : row j ≠ 0) : row j = row i := by
    by_contra hji
    exact h ⟨i, j, hi, hj, Ne.symm hji⟩
  let z (j : Fin t) : ZMod 2 := if row j = 0 then 0 else 1
  let makeVector : ZMod 2 →ₗ[ZMod 2] (Fin t → ZMod 2) := LinearMap.id.smulRight z
  have hfactor : B = makeVector.comp (row i) := by
    apply LinearMap.ext
    intro w
    funext j
    change row j w = row i w * z j
    by_cases hz : row j = 0
    · rw [show z j = 0 from ite_eq_left hz, hz, LinearMap.zero_apply, mul_zero]
    · rw [show z j = 1 from ite_eq_right hz, hrow j hz, mul_one]
  have hrank : Module.finrank (ZMod 2) B.range ≤ 1 := by
    rw [hfactor]
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      ((LinearMap.finrank_range_le makeVector).trans_eq (Module.finrank_self (ZMod 2)))
  omega

end Erdos1160.Higman
