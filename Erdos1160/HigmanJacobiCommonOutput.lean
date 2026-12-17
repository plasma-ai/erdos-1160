module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V W Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- If a linear map has three nonzero values at two inputs and their sum, a polarized
function vanishing off its kernel is zero everywhere. -/
theorem scalar_quadratic_eq_zero_of_diagonal (a : V →ₗ[K] Z) (q : V → K)
    (β : V →ₗ[K] V →ₗ[K] K) (hquad : ∀ v u, q (v + u) = q v + q u + β v u)
    (hdiag : ∀ v, q v • a v = 0) {x y : V}
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hxy : a (x + y) ≠ 0) :
    ∀ v, q v = 0 := by
  have hz (u : V) (hu : a u ≠ 0) : q u = 0 := by
    by_contra hq
    apply hu
    calc
      a u = (q u)⁻¹ • (q u • a u) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
      _ = 0 := by rw [hdiag, smul_zero]
  intro v
  by_cases hv : a v = 0
  · have ht (u : V) (hu : a u ≠ 0) : 0 = q v + β v u := by
      have hvu : a (v + u) ≠ 0 := by rwa [map_add, hv, zero_add]
      simpa only [hz _ hvu, hz _ hu, add_zero] using hquad v u
    have h₁ := ht x hx
    have h₂ := ht y hy
    have h₃ := ht (x + y) hxy
    rw [map_add] at h₃
    linear_combination -h₁ - h₂ + h₃
  · exact hz v hv

/-- A common output functional must vanish when the squares and their polar values span
the second-layer space and two inputs and their sum have nonzero image. -/
theorem common_output_eq_zero_of_diagonal (a : V →ₗ[K] Z) (b : W →ₗ[K] K)
    (q : V → W) (β : V →ₗ[K] V →ₗ[K] W)
    (hquad : ∀ v u, q (v + u) = q v + q u + β v u) (hdiag : ∀ v, b (q v) • a v = 0)
    (hspan : Submodule.span K (Set.range q ∪ Set.range (fun p : V × V => β p.1 p.2)) = ⊤)
    {x y : V} (hx : a x ≠ 0) (hy : a y ≠ 0) (hxy : a (x + y) ≠ 0) :
    b = 0 := by
  have hb (v : V) : b (q v) = 0 :=
    scalar_quadratic_eq_zero_of_diagonal a (b ∘ q) (β.compr₂ b)
      (fun v u => by simp only [Function.comp_apply, LinearMap.compr₂_apply, hquad, map_add])
      hdiag hx hy hxy v
  have hbβ (v u : V) : b (β v u) = 0 := by
    have h := congrArg b (hquad v u)
    simpa only [map_add, hb, add_zero, zero_add] using h.symm
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro w (⟨v, rfl⟩ | ⟨⟨v, u⟩, rfl⟩)
  · exact LinearMap.mem_ker.mpr (hb v)
  · exact LinearMap.mem_ker.mpr (hbβ v u)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.scalar_quadratic_eq_zero_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.scalar_quadratic_eq_zero_of_diagonal

/-- info: 'Erdos1160.Higman.common_output_eq_zero_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.common_output_eq_zero_of_diagonal
