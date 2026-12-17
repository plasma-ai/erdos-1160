module

public import Erdos1160.HigmanThirdLayerRankUnion
public import Erdos1160.ThirdLayerDiagonalChart
import Erdos1160.HigmanJacobiDiagonal
import Erdos1160.ThirdLayerScalarRelations

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A scalar realization of the commutator pairing yields a chart at the exact rank of the
pairing. A nonzero pairing has positive rank. -/
theorem has_diagonalJacobiChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      let r := Module.finrank (ZMod 2) c.flip.range
      (c ≠ 0 → 1 ≤ r) ∧ r ≤ d ∧ ∃ hr : r ≤ k, HasDiagonalJacobiChart d hr G := by
  dsimp only
  intro e c hc
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, h⟩ := exists_diagonalCommutatorPairing_bases c.flip hd hk
  rw [← hrank]
  refine ⟨?_, hrd, hrk, exists_diagonalJacobiChart_of_coordinates hrk bV.equivFun eW e c hc ?_⟩
  · intro hne
    by_contra! hzero
    have hr : r = 0 := by omega
    have hf : c.flip = 0 := by
      apply bV.ext
      intro i
      apply LinearMap.ext
      intro y
      rw [h i y]
      simp [diagonalCommutatorPairing, hr]
    apply hne
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    have he := congrArg (fun f : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 => f x y) hf
    simpa only [LinearMap.flip_apply, LinearMap.zero_apply] using he
  · intro i y
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact h i y

/-- A finite group with third layer of order two and noncentral second layer has a
Jacobi-constrained chart of positive rank. -/
theorem exists_has_diagonalJacobiChart_of_noncentral_second_layer {G : FiniteGrp.{0}} {d k : ℕ}
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2)
    (hNC : ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ center G)
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k) :
    ∃ r, 1 ≤ r ∧ r ≤ d ∧ ∃ hr : r ≤ k, HasDiagonalJacobiChart d hr G := by
  obtain ⟨e, c, _, hc, _, hzero, _⟩ := exists_thirdLayer_scalar_relations hP3
  obtain ⟨hpos, hrd, hrk, hchart⟩ := has_diagonalJacobiChart_of_pairing hd hk e c hc
  exact ⟨_, hpos (fun h => hNC (hzero.mp h)), hrd, hrk, hchart⟩

/-- A scalar commutator pairing of rank at least two puts the group in the
union of the corresponding diagonal chart classes. -/
theorem has_largeRankJacobiChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      2 ≤ Module.finrank (ZMod 2) c.flip.range → HasLargeRankJacobiChart d k G := by
  dsimp only
  intro e c hc hr
  obtain ⟨_, hrd, hrk, hchart⟩ := has_diagonalJacobiChart_of_pairing hd hk e c hc
  exact ⟨⟨⟨_, Nat.lt_succ_of_le hrd⟩, hr, hrk⟩, hchart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.has_diagonalJacobiChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.has_diagonalJacobiChart_of_pairing

/-- info: 'Erdos1160.Higman.exists_has_diagonalJacobiChart_of_noncentral_second_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_has_diagonalJacobiChart_of_noncentral_second_layer

/-- info: 'Erdos1160.Higman.has_largeRankJacobiChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.has_largeRankJacobiChart_of_pairing
