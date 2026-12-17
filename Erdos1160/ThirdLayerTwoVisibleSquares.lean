module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod

/-!
# Square values for a diagonal rank-two pairing
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem eq_of_binary_add_eq_zero {a b : 𝔽₂} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = b := by rw [← add_assoc, h, zero_add]

/-- When the first scalar action is the diagonal pairing of rank two, the
first two square coordinates have this normal form. Three linear functions
on the common kernel of the active coordinates determine their variation. -/
theorem diagonalTwo_visible_square_values {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    (q₀ q₁ : (𝔽₂ × 𝔽₂) × U → 𝔽₂)
    (β₀ β₁ : ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] 𝔽₂)
    (h₀ : ∀ v w, q₀ (v + w) = q₀ v + q₀ w + β₀ v w)
    (h₁ : ∀ v w, q₁ (v + w) = q₁ v + q₁ w + β₁ v w)
    (hdiag : ∀ v, v.1.1 * q₀ v + v.1.2 * q₁ v = 0) :
    ∃ (l₀ l₁ m : U →ₗ[𝔽₂] 𝔽₂) (c e f : 𝔽₂), ∀ u : U,
      (q₀ ((0, 0), u), q₁ ((0, 0), u)) = (l₀ u, l₁ u) ∧
      (q₀ ((1, 0), u), q₁ ((1, 0), u)) = (0, l₁ u + m u + e) ∧
      (q₀ ((0, 1), u), q₁ ((0, 1), u)) = (l₀ u + m u + c, 0) ∧
      (q₀ ((1, 1), u), q₁ ((1, 1), u)) = (m u + f, m u + f) := by
  let V := (𝔽₂ × 𝔽₂) × U
  let x : V := ((1, 0), 0)
  let y : V := ((0, 1), 0)
  let z : U →ₗ[𝔽₂] V := LinearMap.inr _ _ _
  let l₀ := (β₀ x).comp z
  let l₁ := (β₁ y).comp z
  let m₀ := (β₀ y).comp z
  let m₁ := (β₁ x).comp z
  have hx_at (u : U) : x + z u = ((1, 0), u) := by
    change ((1 + 0, 0 + 0), 0 + u) = _
    simp
  have hy_at (u : U) : y + z u = ((0, 1), u) := by
    change ((0 + 0, 1 + 0), 0 + u) = _
    simp
  have hxy_at (u : U) : x + y + z u = ((1, 1), u) := by
    change ((1 + 0 + 0, 0 + 1 + 0), 0 + 0 + u) = _
    simp
  have hx (u : U) : q₀ (x + z u) = 0 := by
    rw [hx_at]
    simpa using hdiag ((1, 0), u)
  have hy (u : U) : q₁ (y + z u) = 0 := by
    rw [hy_at]
    simpa using hdiag ((0, 1), u)
  have hx₀ : q₀ x = 0 := by simpa using hx 0
  have hy₁ : q₁ y = 0 := by simpa using hy 0
  have hq₀ (u : U) : q₀ (z u) = l₀ u := by
    apply eq_of_binary_add_eq_zero
    simpa only [hx, hx₀, zero_add, l₀, LinearMap.comp_apply] using (h₀ x (z u)).symm
  have hq₁ (u : U) : q₁ (z u) = l₁ u := by
    apply eq_of_binary_add_eq_zero
    simpa only [hy, hy₁, zero_add, l₁, LinearMap.comp_apply] using (h₁ y (z u)).symm
  have hy₀ (u : U) : q₀ (y + z u) = l₀ u + m₀ u + q₀ y := by
    rw [h₀, hq₀]
    change q₀ y + l₀ u + m₀ u = _
    ac_rfl
  have hx₁ (u : U) : q₁ (x + z u) = l₁ u + m₁ u + q₁ x := by
    rw [h₁, hq₁]
    change q₁ x + l₁ u + m₁ u = _
    ac_rfl
  have hxy (u : U) : q₀ (x + y + z u) = q₁ (x + y + z u) := by
    apply eq_of_binary_add_eq_zero
    rw [hxy_at]
    simpa using hdiag ((1, 1), u)
  have hxy₀ (u : U) : q₀ (x + y + z u) = m₀ u + q₀ (x + y) := by
    rw [h₀, hq₀, map_add, LinearMap.add_apply]
    change q₀ (x + y) + l₀ u + (l₀ u + m₀ u) = _
    rw [show q₀ (x + y) + l₀ u + (l₀ u + m₀ u) =
      l₀ u + l₀ u + (m₀ u + q₀ (x + y)) by ac_rfl, CharTwo.add_self_eq_zero, zero_add]
  have hxy₁ (u : U) : q₁ (x + y + z u) = m₁ u + q₁ (x + y) := by
    rw [h₁, hq₁, map_add, LinearMap.add_apply]
    change q₁ (x + y) + l₁ u + (m₁ u + l₁ u) = _
    rw [show q₁ (x + y) + l₁ u + (m₁ u + l₁ u) =
      l₁ u + l₁ u + (m₁ u + q₁ (x + y)) by ac_rfl, CharTwo.add_self_eq_zero, zero_add]
  have hconst : q₀ (x + y) = q₁ (x + y) := by simpa using hxy 0
  have hm (u : U) : m₀ u = m₁ u := by
    have h := hxy u
    rw [hxy₀, hxy₁, ← hconst] at h
    exact add_right_cancel h
  refine ⟨l₀, l₁, m₀, q₀ y, q₁ x, q₀ (x + y), fun u => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Prod.ext (hq₀ u) (hq₁ u)
  · rw [← hx_at u]
    exact Prod.ext (hx u) (by rw [hx₁, ← hm])
  · rw [← hy_at u]
    exact Prod.ext (hy₀ u) (hy u)
  · rw [← hxy_at u]
    exact Prod.ext (hxy₀ u) (by rw [hxy₁, ← hm, ← hconst])

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.diagonalTwo_visible_square_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.diagonalTwo_visible_square_values
