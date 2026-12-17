module

public import Erdos1160.HigmanCentralThirdLayerEightProfiles

import Erdos1160.ElementaryThirdLayerLineSquareHigher
import Erdos1160.HigmanBinaryCoordinateMaps
import Erdos1160.HigmanBinaryRankOneFactor
import Erdos1160.ThirdLayerCommonInputPencil

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- Two independent lower functionals and the common-input factorization.
The lower basis can retain both functionals while supporting the action on three coordinates. -/
theorem exists_rankOneEightThirdLayer_supported_data {G : FiniteGrp.{0}}
    (h : HasCentralThirdLayerEightRankAtMostOne G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G)
      (a : V →ₗ[ZMod 2] ZMod 2) (B : W →ₗ[ZMod 2] EightCoordinateSpace)
      (b₀ b₁ : W →ₗ[ZMod 2] ZMod 2),
      RepresentsEightLayerPairing e c ∧ a ≠ 0 ∧ b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ b₀ ≠ b₁ ∧
      (∀ w v, c w v = a v • B w) ∧
      ((∃ i j : Fin 3, b₀ = (LinearMap.proj i).comp B ∧ b₁ = (LinearMap.proj j).comp B) ∨
        ∃ z, ∀ w, B w = b₀ w • z) ∧
      (∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 1) ∧
      (∃ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, ∀ w v, l (c w v) = a v * b₀ w) ∧
      ((∃ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, ∀ w v, l (c w v) = a v * b₁ w) ∨
        (∀ x y : G, b₁ (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0)) := by
  obtain ⟨hcent, e, c, hc, hne, hr⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let Y := EightCoordinateSpace
  let : Finite W := finite_exponentTwoLayerSpace R
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  let φ : Multiplicative Y →* G := K.subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  have hs : Submodule.span (ZMod 2) (Set.range (fun p : W × V => c p.1 p.2)) ≠ ⊥ := by
    intro hbot
    apply hne
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    have hm : c w v ∈ Submodule.span (ZMod 2) (Set.range (fun p : W × V => c p.1 p.2)) :=
      Submodule.subset_span ⟨(w, v), rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact hm
  obtain ⟨a, ha, B, hfac, hB⟩ := thirdLayer_rankOne_pencil_common_input φ hφ c hc hr hs
  by_cases h₂ : 2 ≤ Module.finrank (ZMod 2) B.range
  · obtain ⟨i, j, hi, hj, hij⟩ := exists_distinct_nonzero_binary_coordinate_maps B h₂
    refine ⟨e, c, a, B, (LinearMap.proj i).comp B, (LinearMap.proj j).comp B,
      hc, ha, hi, hj, hij, hfac, Or.inl ⟨i, j, rfl, rfl⟩,
      hr, ⟨LinearMap.proj i, ?_⟩, Or.inl ⟨LinearMap.proj j, ?_⟩⟩
    · intro w v
      rw [hfac, map_smul, smul_eq_mul]
      rfl
    · intro w v
      rw [hfac, map_smul, smul_eq_mul]
      rfl
  · have h₁ : Module.finrank (ZMod 2) B.range = 1 := by
      have h₀ : Module.finrank (ZMod 2) B.range ≠ 0 := by
        intro hz
        exact hs (hB.symm.trans (Submodule.finrank_eq_zero.mp hz))
      omega
    obtain ⟨b, z, hb, hz, hbz⟩ := exists_binary_rankOne_factors B h₁
    have hline (w : W) (v : V) : c w v = (a v * b w) • z := by
      have hBw : B w = b w • z := (LinearMap.congr_fun hbz w).symm
      rw [hfac, hBw, smul_smul]
    obtain ⟨l, s, _, _, _, hτ, hτb, hzero⟩ :=
      elementaryThirdLayer_line_squareFunctional_order_eight hcent e c a b z hc hline ha hb hz
    have hz₁ : ∃ i : Fin 3, z i = 1 := by
      by_contra! h
      apply hz
      funext i
      have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide +kernel
      exact (hcases (z i)).resolve_right (h i)
    obtain ⟨i, hi⟩ := hz₁
    refine ⟨e, c, a, B, b, l.comp s, hc, ha, hb, hτ, hτb.symm, hfac,
      Or.inr ⟨z, fun w => (LinearMap.congr_fun hbz w).symm⟩,
      hr, ⟨LinearMap.proj i, ?_⟩, Or.inr hzero⟩
    intro w v
    rw [hline]
    change ((a v * b w) • z) i = _
    rw [Pi.smul_apply, hi, smul_eq_mul, mul_one]

/-- Two independent lower functionals are available in every nonzero
rank-one order-eight pencil. Each is either an action projection
with the common upper functional or vanishes on all projected commutators. -/
theorem exists_rankOneEightThirdLayer_functionals {G : FiniteGrp.{0}}
    (h : HasCentralThirdLayerEightRankAtMostOne G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G)
      (a : V →ₗ[ZMod 2] ZMod 2) (b₀ b₁ : W →ₗ[ZMod 2] ZMod 2),
      RepresentsEightLayerPairing e c ∧ a ≠ 0 ∧ b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ b₀ ≠ b₁ ∧
      (∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 1) ∧
      (∃ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, ∀ w v, l (c w v) = a v * b₀ w) ∧
      ((∃ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, ∀ w v, l (c w v) = a v * b₁ w) ∨
        (∀ x y : G, b₁ (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0)) := by
  obtain ⟨e, c, a, _, b₀, b₁, hc, ha, hb₀, hb₁, hb, _, _, hr, hfirst, hsecond⟩ :=
    exists_rankOneEightThirdLayer_supported_data h
  exact ⟨e, c, a, b₀, b₁, hc, ha, hb₀, hb₁, hb, hr, hfirst, hsecond⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_rankOneEightThirdLayer_functionals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankOneEightThirdLayer_functionals

/-- info: 'Erdos1160.Higman.exists_rankOneEightThirdLayer_supported_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankOneEightThirdLayer_supported_data
