module

public import Erdos1160.HigmanCentralThirdLayerEightIntrinsic
public import Erdos1160.HigmanJointThreeScalarCount

import Erdos1160.HigmanCentralThirdLayerDiagonalChart
import Erdos1160.HigmanJacobiDiagonal

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- A diagonal first action and the vector Jacobi relation give a chart retaining
all three scalar Jacobi equations. -/
theorem exists_centralThirdLayer_diagonalJointEightChart_of_coordinates
    {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c)
    (hd : ∀ i a, c a (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hk i (w a)) :
    ∃ C : CentralThirdLayerRelatorData d k 3,
      (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
      JointThreeScalarRelators hk (fun _ _ => True) C ∧ Nonempty (CentralThirdLayerChart C G) := by
  obtain ⟨C, hA, hjac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  have hOther (l : Fin 3) :
      jacobiCoefficientMap (scalarArrayPairing (fun i j => C.action i j l)) (fun p => (C.coeff p).1) = 0 := by
    let f (i : Fin d) : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ((c.compr₂ (LinearMap.proj l)).flip (v.symm (Pi.single i 1))).comp w.symm.toLinearMap
    have hf (i : Fin d) : scalarArrayPairing (fun i j => C.action i j l) i = f i := by
      apply (Pi.basisFun (ZMod 2) (Fin k)).ext
      intro j
      rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
      exact congrFun (hA i j) l
    have hf' (i : Fin d) (x : Fin k → ZMod 2) :
        scalarArrayPairing (fun i j => C.action i j l) i x = c (w.symm x) (v.symm (Pi.single i 1)) l :=
      congrArg (fun L : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 => L x) (hf i)
    funext q
    change scalarArrayPairing (fun i j => C.action i j l) q.val.1
        (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      scalarArrayPairing (fun i j => C.action i j l) q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      scalarArrayPairing (fun i j => C.action i j l) q.val.2.2
        (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [hf', Pi.add_apply, Pi.zero_apply] using congrFun (hjac q) l
  refine ⟨C, hA, ⟨⟨?_, ?_⟩, trivial, hOther 1, hOther 2⟩, hChart⟩
  · intro i j
    rw [hA, hd, LinearEquiv.apply_symm_apply]
  · funext q
    change diagonalCommutatorPairing hk q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [Pi.add_apply, Pi.zero_apply, hd, LinearEquiv.apply_symm_apply] using congrFun (hjac q) 0

/-- Normalize the first scalar at its exact rank while preserving the Jacobi
relations and the rank caps on the other scalar actions. -/
theorem exists_diagonalJointEightChart {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c) :
    ∃ (r : ℕ) (_ : r ≤ d) (hrk : r ≤ k),
      r = Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range ∧
      ∃ C : CentralThirdLayerRelatorData d k 3,
        JointThreeScalarRelators hrk (fun _ _ => True) C ∧
        (∀ (l : Fin 3) (s : ℕ), Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj l)).flip.range ≤ s →
          HasBinaryArrayRankAtMost s (fun i j => C.action i j l)) ∧
        Nonempty (CentralThirdLayerChart C G) := by
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, hdia⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (eW a) := by
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact hdia i a
  obtain ⟨C, hA, hC, hChart⟩ :=
    exists_centralThirdLayer_diagonalJointEightChart_of_coordinates hrk bV.equivFun eW hcent e c hc hdiag
  refine ⟨r, hrd, hrk, hrank, C, hC, ?_, hChart⟩
  intro l s hs
  let x (i : Fin d) := bV.equivFun.symm (Pi.single i 1)
  let y (j : Fin k) := eW.symm (Pi.single j 1)
  have he : (fun i j => C.action i j l) = fun i j => (c.compr₂ (LinearMap.proj l)).flip (x i) (y j) := by
    funext i j
    exact congrFun (hA i j) l
  rw [he]
  exact hasBinaryArrayRankAtMost_of_pairing s _ hs x y

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_diagonalJointEightChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalJointEightChart
