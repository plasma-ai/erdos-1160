module

public import Erdos1160.BinaryTwoFirstCoordinate
public import Erdos1160.ElementaryThirdLayerPairing
public import Erdos1160.HigmanBinaryRankOneFactor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2
local notation "B₂" => (Fin 2 → 𝔽₂)

/-- A nonzero bilinear map with proper image span and scalar rank at most
one can be written as a rank-one pairing in the first output coordinate. -/
theorem exists_binary_lineImage_pairing_coordinates {V W : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]
    (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B₂) (hc : c ≠ 0)
    (hspan : Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) ≠ ⊤)
    (hrank : ∀ ℓ : B₂ →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).flip.range ≤ 1) :
    ∃ (u : B₂ ≃ₗ[𝔽₂] B₂) (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] 𝔽₂),
      a ≠ 0 ∧ b ≠ 0 ∧ ∀ w v, u (c w v) = a v • Pi.single 0 (b w) := by
  let S := Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2))
  obtain ⟨ℓ, hℓ, hS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hspan)
  obtain ⟨t, ht⟩ := exists_binaryTwoLinearEquiv_first_coordinate ℓ hℓ
  let u := t.trans (LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ (Equiv.swap (0 : Fin 2) 1))
  have hsecond (w : W) (v : V) : u (c w v) 1 = 0 := by
    change t (c w v) (Equiv.swap (0 : Fin 2) 1 1) = 0
    rw [Equiv.swap_apply_right, ht]
    exact LinearMap.mem_ker.mp (hS (Submodule.subset_span ⟨(w, v), rfl⟩))
  let ℓ₀ := (LinearMap.proj (0 : Fin 2)).comp u.toLinearMap
  let p := (c.compr₂ ℓ₀).flip
  have hfirst (w : W) (v : V) : p v w = u (c w v) 0 := rfl
  have hp : p ≠ 0 := by
    intro hp
    apply hc
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    change c w v = 0
    apply u.injective
    rw [map_zero]
    funext i
    fin_cases i
    · have h := hfirst w v
      rw [hp, LinearMap.zero_apply, LinearMap.zero_apply] at h
      exact h.symm
    · exact hsecond w v
  have hpRank : Module.finrank 𝔽₂ p.range = 1 := by
    apply le_antisymm (hrank ℓ₀)
    exact Submodule.one_le_finrank_iff.mpr (fun h => hp (LinearMap.range_eq_bot.mp h))
  obtain ⟨a, b, ha, hb, hab⟩ := exists_binary_rankOne_factors p hpRank
  refine ⟨u, a, b, ha, hb, fun w v => ?_⟩
  funext i
  fin_cases i
  · have h : a v • b w = p v w := congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f v w) hab
    simp only [Pi.smul_apply]
    exact (hfirst w v).symm.trans h.symm
  · simp [hsecond]

/-- Changing the central coordinates of a line-image pairing preserves the
full commutator in the original group. -/
theorem exists_fourLayer_linePairing_realization {G : Type*} [Group G] [Finite G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative B₂) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B₂),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      c ≠ 0 → Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) ≠ ⊤ →
      (∀ ℓ : B₂ →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).flip.range ≤ 1) →
      ∃ (e' : K ≃* Multiplicative B₂) (c' : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B₂)
        (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] 𝔽₂),
        a ≠ 0 ∧ b ≠ 0 ∧
        (∀ (y : R) (x : G), ((e'.symm (Multiplicative.ofAdd (c' (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) ∧
        ∀ (w : W) (v : V), c' w v = a v • (Pi.single 0 (b w) : B₂) := by
  intro R K V W qV qW e c hc hne hspan hrank
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  obtain ⟨u, a, b, ha, hb, h⟩ := exists_binary_lineImage_pairing_coordinates c hne hspan hrank
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨e', c', a, b, ha, hb, ?_, h⟩
  intro y x
  change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (qW y) (qV x)))))) : G) = ⁅(y : G), x⁆
  rw [u.symm_apply_apply]
  exact hc y x

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_lineImage_pairing_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_lineImage_pairing_coordinates

/-- info: 'Erdos1160.Higman.exists_fourLayer_linePairing_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_fourLayer_linePairing_realization
