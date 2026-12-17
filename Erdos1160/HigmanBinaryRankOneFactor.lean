module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- A binary map with one-dimensional image is a scalar functional times a nonzero vector. -/
theorem exists_binary_rankOne_factors (f : V →ₗ[ZMod 2] W)
    (hf : Module.finrank (ZMod 2) f.range = 1) :
    ∃ (α : V →ₗ[ZMod 2] ZMod 2) (u : W), α ≠ 0 ∧ u ≠ 0 ∧ α.smulRight u = f := by
  obtain ⟨e : ZMod 2 ≃ₗ[ZMod 2] f.range⟩ :=
    Module.nonempty_linearEquiv_of_finrank_eq_one hf
  let α := e.symm.toLinearMap.comp f.rangeRestrict
  let u : W := e 1
  refine ⟨α, u, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (e 1).property
    have hx' : f.rangeRestrict x = e 1 := Subtype.ext hx
    have he := congrArg (fun g : V →ₗ[ZMod 2] ZMod 2 => g x) h
    change e.symm (f.rangeRestrict x) = 0 at he
    rw [hx', e.symm_apply_apply] at he
    exact one_ne_zero he
  · intro h
    have he : e 1 = 0 := Subtype.ext h
    exact one_ne_zero (e.injective (he.trans (e.map_zero).symm))
  · apply LinearMap.ext
    intro x
    have he (c : ZMod 2) : e c = c • e 1 := by
      calc
        e c = e (c • (1 : ZMod 2)) := by simp
        _ = c • e 1 := e.map_smul c 1
    change e.symm (f.rangeRestrict x) • (e 1 : W) = f x
    have hs := (he (e.symm (f.rangeRestrict x))).symm
    rw [e.apply_symm_apply] at hs
    exact congrArg Subtype.val hs

end Erdos1160.Higman
