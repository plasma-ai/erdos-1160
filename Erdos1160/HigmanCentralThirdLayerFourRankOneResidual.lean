module

public import Erdos1160.HigmanCentralThirdLayerFourRankTwoIntrinsic
public import Erdos1160.BinaryTwoFirstCoordinate

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private abbrev FourCoordinateSpace := Fin 2 → ZMod 2

private abbrev FourCentralCoordinates (G : Type*) [Group G] :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative FourCoordinateSpace

private abbrev FourLayerPairing (G : Type*) [Group G] :=
  ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) →ₗ[ZMod 2]
    ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] FourCoordinateSpace

private def RepresentsFourLayerPairing {G : Type*} [Group G]
    (e : FourCentralCoordinates G) (c : FourLayerPairing G) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let qV (x : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  ∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆

private theorem exists_first_coordinate_realization {G : Type*} [Group G]
    (e : FourCentralCoordinates G) (c : FourLayerPairing G) (hc : RepresentsFourLayerPairing e c)
    (l : FourCoordinateSpace →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    ∃ (e' : FourCentralCoordinates G) (c' : FourLayerPairing G),
      RepresentsFourLayerPairing e' c' ∧ c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
  obtain ⟨u, hu⟩ := exists_binaryTwoLinearEquiv_first_coordinate l hl
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨e', c', ?_, ?_⟩
  · intro y x
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let qV (g : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let qW (a : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (qW y) (qV x)))))) : G) = ⁅(y : G), x⁆
    rw [LinearEquiv.symm_apply_apply]
    exact hc y x
  · apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact hu (c a b)

private theorem scalarRank_zero {G : Type*} [Group G] (c : FourLayerPairing G) :
    Module.finrank (ZMod 2) (c.compr₂ (0 : FourCoordinateSpace →ₗ[ZMod 2] ZMod 2)).flip.range = 0 := by
  have h : (c.compr₂ (0 : FourCoordinateSpace →ₗ[ZMod 2] ZMod 2)).flip = 0 := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    rfl
  rw [h, LinearMap.range_zero, finrank_bot]

private theorem scalarRank_le_two_of_not_large {G : FiniteGrp.{0}}
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : FourCentralCoordinates G) (c : FourLayerPairing G) (hc : RepresentsFourLayerPairing e c)
    (hLarge : ¬ HasCentralThirdLayerFourLargeScalar G) (l : FourCoordinateSpace →ₗ[ZMod 2] ZMod 2) :
    Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 2 := by
  by_cases hl : l = 0
  · rw [hl, scalarRank_zero]
    decide
  · by_contra! hr
    obtain ⟨e', c', hc', hmatch⟩ := exists_first_coordinate_realization e c hc l hl
    apply hLarge
    refine ⟨hcent, e', c', hc', ?_⟩
    rw [hmatch]
    exact hr

/-- Excluding the large and rank-two branches leaves only rank-one or zero
scalar pairings, independently of the chosen central coordinates. -/
theorem scalarRank_le_one_of_not_centralThirdLayerFour_branches {G : FiniteGrp.{0}}
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (hLarge : ¬ HasCentralThirdLayerFourLargeScalar G) (hTwo : ¬ HasCentralThirdLayerFourRankTwo G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin 2 → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      ∀ l : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 1 := by
  dsimp only
  intro e c hc l
  by_cases hl : l = 0
  · rw [hl, scalarRank_zero]
    decide
  · by_contra! hr
    obtain ⟨e', c', hc', hmatch⟩ := exists_first_coordinate_realization e c hc l hl
    have hr0 : Module.finrank (ZMod 2) (c'.compr₂ (LinearMap.proj 0)).flip.range = 2 := by
      rw [hmatch]
      have ht := scalarRank_le_two_of_not_large hcent e c hc hLarge l
      omega
    have hr1 := scalarRank_le_two_of_not_large hcent e' c' hc' hLarge (LinearMap.proj 1)
    exact hTwo ⟨hcent, e', c', hc', hr0, hr1⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.scalarRank_le_one_of_not_centralThirdLayerFour_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.scalarRank_le_one_of_not_centralThirdLayerFour_branches
