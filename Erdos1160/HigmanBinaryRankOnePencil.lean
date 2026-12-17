module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Prod

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private theorem binary_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide +kernel

/-- A nonzero binary functional takes the value one. -/
theorem exists_binary_evaluation_one (α : V →ₗ[ZMod 2] ZMod 2) (hα : α ≠ 0) :
    ∃ x, α x = 1 := by
  by_contra h
  apply hα
  apply LinearMap.ext
  intro x
  exact (binary_eq_zero_or_one (α x)).resolve_right fun hx => h ⟨x, hx⟩

/-- Distinct binary functionals admit a vector where the nonzero first
functional is one and the second functional vanishes. -/
theorem exists_binary_evaluation_one_zero (α β : V →ₗ[ZMod 2] ZMod 2)
    (hα : α ≠ 0) (hαβ : α ≠ β) :
    ∃ x, α x = 1 ∧ β x = 0 := by
  classical
  have hne : ∃ x, α x ≠ β x := by
    by_contra! h
    exact hαβ (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hne
  rcases binary_eq_zero_or_one (α x) with hxα | hxα
  · have hxβ := (binary_eq_zero_or_one (β x)).resolve_left fun h => hx (hxα.trans h.symm)
    obtain ⟨y, hyα⟩ := exists_binary_evaluation_one α hα
    rcases binary_eq_zero_or_one (β y) with hyβ | hyβ
    · exact ⟨y, hyα, hyβ⟩
    · refine ⟨y + x, ?_, ?_⟩
      · simp [hyα, hxα]
      · simp [hyβ, hxβ, show (1 : ZMod 2) + 1 = 0 by decide +kernel]
  · have hxβ := (binary_eq_zero_or_one (β x)).resolve_right fun h => hx (hxα.trans h.symm)
    exact ⟨x, hxα, hxβ⟩

/-- Two nonzero rank-one binary maps whose sum has rank at most one share an input
functional or an output vector. -/
theorem binary_rankOne_pencil_eq_factors (α β : V →ₗ[ZMod 2] ZMod 2) (u w : W)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (hRank : Module.finrank (ZMod 2) (α.smulRight u + β.smulRight w).range ≤ 1) :
    α = β ∨ u = w := by
  by_cases hαβ : α = β
  · exact Or.inl hαβ
  right
  let f := α.smulRight u + β.smulRight w
  let out : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] W :=
    (LinearMap.id.smulRight u).coprod (LinearMap.id.smulRight w)
  have hf : f.range ≤ out.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(α x, β x), rfl⟩
  let : FiniteDimensional (ZMod 2) f.range :=
    FiniteDimensional.of_injective (Submodule.inclusion hf) (Submodule.inclusion_injective hf)
  obtain ⟨x, hxα, hxβ⟩ := exists_binary_evaluation_one_zero α β hα hαβ
  obtain ⟨y, hyβ, hyα⟩ := exists_binary_evaluation_one_zero β α hβ (Ne.symm hαβ)
  have hu' : u ∈ f.range := ⟨x, by simp [f, hxα, hxβ]⟩
  have hw' : w ∈ f.range := ⟨y, by simp [f, hyα, hyβ]⟩
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp (show Module.finrank (ZMod 2) f.range ≤ 1 from hRank)
  obtain ⟨a, ha⟩ := hv ⟨u, hu'⟩
  obtain ⟨b, hb⟩ := hv ⟨w, hw'⟩
  have hau : a • (v : W) = u := congrArg Subtype.val ha
  have hbw : b • (v : W) = w := congrArg Subtype.val hb
  have ha₁ := (binary_eq_zero_or_one a).resolve_left fun ha₀ => hu (by simpa [ha₀] using hau.symm)
  have hb₁ := (binary_eq_zero_or_one b).resolve_left fun hb₀ => hw (by simpa [hb₀] using hbw.symm)
  rw [ha₁, one_smul] at hau
  rw [hb₁, one_smul] at hbw
  exact hau.symm.trans hbw

end Erdos1160.Higman
