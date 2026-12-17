module

public import Erdos1160.BinaryAlternatingBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- A nonzero alternating form over the binary field has rank at least two. -/
theorem two_le_finrank_range_of_binary_alternating_ne_zero {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    (B : LinearMap.BilinForm (ZMod 2) W) (hAlt : B.IsAlt) (hne : B ≠ 0) :
    2 ≤ Module.finrank (ZMod 2) B.range := by
  have hbin : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  obtain ⟨x, y, hxy⟩ : ∃ x y : W, B x y = 1 := by
    by_contra! h
    apply hne
    ext x y
    exact (hbin (B x y)).resolve_right (h x y)
  have hyx : B y x = 1 := by rw [← hAlt.neg_eq x y, hxy]; decide
  let f : B.range →ₗ[ZMod 2] ZMod 2 × ZMod 2 := {
    toFun r := (r.val x, r.val y)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hf : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨B.rangeRestrict (a • y + b • x), ?_⟩
    change (B (a • y + b • x) x, B (a • y + b • x) y) = (a, b)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyx, hxy,
      hAlt.self_eq_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  simpa [Module.finrank_prod] using f.finrank_le_finrank_of_surjective hf

end Erdos1160

/-- info: 'Erdos1160.two_le_finrank_range_of_binary_alternating_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_le_finrank_range_of_binary_alternating_ne_zero
