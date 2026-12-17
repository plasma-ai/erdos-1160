module

public import Erdos1160.CyclicThirdLayerPairing
public import Erdos1160.Classes

import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A central cyclic third layer of order four whose binary
commutator pairing has rank at least three. -/
def HasCentralCyclicThirdLayerFourLargeRank (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  K ≤ center G ∧
    ∃ (e : K ≃* Multiplicative (ZMod 4))
        (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd ((2 * (c (qW y) (qV x)).val : ℕ) : ZMod 4))) : G) = ⁅(y : G), x⁆) ∧
      3 ≤ Module.finrank (ZMod 2) c.flip.range

/-- A central cyclic third layer of order four whose binary
commutator pairing has rank two. -/
def HasCentralCyclicThirdLayerFourRankTwo (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  K ≤ center G ∧
    ∃ (e : K ≃* Multiplicative (ZMod 4))
        (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd ((2 * (c (qW y) (qV x)).val : ℕ) : ZMod 4))) : G) = ⁅(y : G), x⁆) ∧
      Module.finrank (ZMod 2) c.flip.range = 2

/-- A central cyclic third layer of order four whose binary
commutator pairing has rank one and whose second layer is noncentral. -/
def HasCentralCyclicThirdLayerFourRankOne (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  K ≤ center G ∧ ¬ R ≤ center G ∧
    ∃ (e : K ≃* Multiplicative (ZMod 4))
        (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd ((2 * (c (qW y) (qV x)).val : ℕ) : ZMod 4))) : G) = ⁅(y : G), x⁆) ∧
      Module.finrank (ZMod 2) c.flip.range = 1

/-- Cyclic coordinates of order four determine the third-layer size. -/
theorem card_thirdLayer_of_cyclicFour {G : Type*} [Group G]
    (e : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (ZMod 4)) :
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 2 := by
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_zmod 4

/-- The second layer is noncentral and the third layer is central cyclic
of order four. -/
def HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 4 ∧ IsCyclic K

/-- Every cyclic order-four profile with noncentral second layer has
nonzero binary action rank. -/
theorem centralCyclicThirdLayerOrderFour_cover {G : FiniteGrp.{0}}
    (h : HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour G) :
    HasCentralCyclicThirdLayerFourLargeRank G ∨ HasCentralCyclicThirdLayerFourRankTwo G ∨
      HasCentralCyclicThirdLayerFourRankOne G := by
  obtain ⟨hncent, hcent, hcard, hcyc⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have he : Nonempty (K ≃* Multiplicative (ZMod 4)) := by
    have u := (zmodCyclicMulEquiv hcyc).symm
    rw [hcard] at u
    exact ⟨u⟩
  obtain ⟨e⟩ := he
  obtain ⟨c, hc⟩ := exists_cyclicThirdLayer_commutator_pairing hcent e
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  have hpos : 0 < Module.finrank (ZMod 2) c.flip.range := by
    by_contra! hzero
    have hr₀ : Module.finrank (ZMod 2) c.flip.range = 0 := Nat.eq_zero_of_le_zero hzero
    have hcz : c.flip = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr₀)
    have hc0 (u : W) (v : V) : c u v = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun hcz v) u
    apply hncent
    intro y hy
    rw [mem_center_iff]
    intro x
    have hcomm : ⁅y, x⁆ = 1 := by
      simpa [hc0] using (hc ⟨y, hy⟩ x).symm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  by_cases hl : 3 ≤ Module.finrank (ZMod 2) c.flip.range
  · exact Or.inl ⟨hcent, e, c, hc, hl⟩
  by_cases h2 : Module.finrank (ZMod 2) c.flip.range = 2
  · exact Or.inr (Or.inl ⟨hcent, e, c, hc, h2⟩)
  exact Or.inr (Or.inr ⟨hcent, hncent, e, c, hc, by omega⟩)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralCyclicThirdLayerOrderFour_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralCyclicThirdLayerOrderFour_cover
