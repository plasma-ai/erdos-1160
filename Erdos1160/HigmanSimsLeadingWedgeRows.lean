module

public import Erdos1160.HigmanLeadingHyperplane
public import Erdos1160.HigmanSimsDecomposableLeadingCount
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Dual.Basis

import Mathlib.Algebra.Field.ZMod

/-!
# Independent decomposable rows in the leading strict-pair table
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]
variable {d r q : ℕ}

/-- Restrict the scalar pairing of a target functional to strict pairs
of vectors of the source basis. -/
noncomputable def simsLeadingCovectorRow (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (bV : Module.Basis (Fin d) 𝔽₂ V) :
    Module.Dual 𝔽₂ W →ₗ[𝔽₂] SimsLeadingForm d where
  toFun a p := a (β (bV p.val.1) (bV p.val.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The strict-pair coefficient table in the fixed target coordinates. -/
noncomputable def simsLeadingTable (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W) :
    SimsLeadingMatrix d r :=
  fun i => simsLeadingCovectorRow β bV (bW.coord i)

/-- For an alternating pairing with spanning values, the strict entries
determine the target covector. -/
theorem simsLeadingCovectorRow_injective (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (halt : ∀ x, β x x = 0)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤) :
    Function.Injective (simsLeadingCovectorRow β bV) := by
  intro a b hab
  have hAlt (f : Module.Dual 𝔽₂ W) : (scalarLeadingForm β f).IsAlt := by
    intro x
    change f (β x x) = 0
    rw [halt, map_zero]
  have hstrict (i j : Fin d) (hij : i < j) :
      scalarLeadingForm β a (bV i) (bV j) = scalarLeadingForm β b (bV i) (bV j) :=
    congrFun hab ⟨(i, j), hij⟩
  apply scalarLeadingForm_injective β hspan
  apply LinearMap.ext_basis bV bV
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hstrict i j hij
  · exact ((hAlt a).self_eq_zero (bV i)).trans ((hAlt b).self_eq_zero (bV i)).symm
  · rw [← (hAlt a).neg_eq (bV j) (bV i), ← (hAlt b).neg_eq (bV j) (bV i), hstrict j i hji]

/-- The images of all target covectors are precisely the span of the
fixed target coordinate rows. -/
theorem simsLeadingCovectorRow_range (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W) :
    (simsLeadingCovectorRow β bV).range = simsLeadingRowSpan (simsLeadingTable β bV bW) := by
  classical
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have h := congrArg (simsLeadingCovectorRow β bV) (bW.sum_dual_apply_smul_coord f)
    simp only [map_sum, map_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨bW.coord i, rfl⟩

/-- Independent target covectors with factored scalar forms give the
independent decomposable rows required by the finite leading count. -/
theorem hasSimsDecomposableLeadingSpan_of_factor (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W)
    (halt : ∀ x, β x x = 0) (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (a : Fin q → Module.Dual 𝔽₂ W) (ha : LinearIndependent 𝔽₂ a)
    (u v : Fin q → Module.Dual 𝔽₂ V)
    (hfactor : ∀ i x y, a i (β x y) = u i x * v i y - u i y * v i x) :
    HasSimsDecomposableLeadingSpan (simsLeadingTable β bV bW) q := by
  let u' (i : Fin q) (j : Fin d) := u i (bV j)
  let v' (i : Fin q) (j : Fin d) := v i (bV j)
  have hrow (i : Fin q) :
      simsLeadingCovectorRow β bV (a i) = simsLeadingWedge (u' i) (v' i) := by
    funext p
    exact hfactor i (bV p.val.1) (bV p.val.2)
  refine ⟨u', v', fun i => ?_, ?_⟩
  · rw [← hrow, ← simsLeadingCovectorRow_range]
    exact ⟨a i, rfl⟩
  · have h := ha.map' (simsLeadingCovectorRow β bV)
      (LinearMap.ker_eq_bot.mpr (simsLeadingCovectorRow_injective β bV halt hspan))
    change LinearIndependent 𝔽₂ (fun i => simsLeadingCovectorRow β bV (a i)) at h
    simpa only [hrow] using h

/-- A bound on the span of the values on one hyperplane gives a
decomposable family of the corresponding codimension. -/
theorem hasSimsDecomposableLeadingSpan_of_hyperplane (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (bW : Module.Basis (Fin r) 𝔽₂ W)
    (halt : ∀ x, β x x = 0) (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (α : Module.Dual 𝔽₂ V) (z : V) (hz : α z = 1)
    (U : Submodule 𝔽₂ W) (hU : ∀ x y, α x = 0 → α y = 0 → β x y ∈ U) :
    HasSimsDecomposableLeadingSpan (simsLeadingTable β bV bW)
      (Module.finrank 𝔽₂ W - Module.finrank 𝔽₂ U) := by
  let : Module.Finite 𝔽₂ W := Module.Finite.of_basis bW
  obtain ⟨a, ha, hfactor⟩ := exists_scalarLeadingWedges_of_hyperplane β halt α z hz U hU
  exact hasSimsDecomposableLeadingSpan_of_factor β bV bW halt hspan a ha
    (fun _ => α) (fun i => (a i).comp (β z)) hfactor

end Erdos1160.Higman
