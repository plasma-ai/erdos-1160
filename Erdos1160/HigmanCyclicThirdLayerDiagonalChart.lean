module

public import Erdos1160.HigmanCyclicChartAttachmentData
public import Erdos1160.HigmanCyclicChartAttachmentJacobi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- Diagonalized cyclic third-layer actions give a chart carrying the
Jacobi equations and the strict second-layer commutator coefficients. -/
theorem exists_cyclicThirdLayer_diagonalChart_of_coordinates {G : Type*} [Group G] [Finite G] {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 4)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd ((2 * (c (qW y) (qV x)).val : ℕ) : ZMod 4))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : CyclicThirdLayerRelatorData d k,
        (C.action = fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
        jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (C.coeff p).1) = 0 ∧
        (∀ p : Idx d, p.val.1 < p.val.2 → ∃ x y : G,
          (C.coeff p).1 = w (qW ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩)) ∧
        Nonempty (CyclicThirdLayerChart C G) := by
  dsimp only
  intro e c hc hd
  obtain ⟨D⟩ := exists_cyclicDiagonalChartData hk v w hcent e c hc hd
  refine ⟨D.relators, D.action, cyclicDiagonalRelators_jacobi hk hcent w e D.relators D.x
    D.strictCoeff D.actionLift, ?_, D.chart⟩
  intro p hp
  exact ⟨D.x p.val.1, D.x p.val.2, D.strictCoeff p hp⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_cyclicThirdLayer_diagonalChart_of_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_cyclicThirdLayer_diagonalChart_of_coordinates
