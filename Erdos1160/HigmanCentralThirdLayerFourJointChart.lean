module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanJointTwoScalarCount

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A normalized scalar pairing and the vector Jacobi relation give a chart retaining
both scalar Jacobi equations. -/
theorem exists_centralThirdLayer_diagonalJointChart_of_coordinates
    {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin 2 → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : CentralThirdLayerRelatorData d k 2,
        (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
        JointTwoScalarRelators hk (fun _ => True) C ∧ Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc hd
  obtain ⟨C, hA, hjac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  refine ⟨C, hA, ⟨⟨?_, ?_⟩, trivial, ?_⟩, hChart⟩
  · intro i j
    rw [hA, hd, LinearEquiv.apply_symm_apply]
  · funext q
    change diagonalCommutatorPairing hk q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [Pi.add_apply, Pi.zero_apply, hd, LinearEquiv.apply_symm_apply] using congrFun (hjac q) 0
  · let A : Fin d → Fin k → ZMod 2 := fun i j => C.action i j 1
    let f (i : Fin d) : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ((c.compr₂ (LinearMap.proj 1)).flip (v.symm (Pi.single i 1))).comp w.symm.toLinearMap
    have hf (i : Fin d) : scalarArrayPairing A i = f i := by
      apply (Pi.basisFun (ZMod 2) (Fin k)).ext
      intro j
      rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
      exact congrFun (hA i j) 1
    have hf' (i : Fin d) (x : Fin k → ZMod 2) : scalarArrayPairing A i x = c (w.symm x) (v.symm (Pi.single i 1)) 1 :=
      congrArg (fun L : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 => L x) (hf i)
    funext q
    change scalarArrayPairing A q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      scalarArrayPairing A q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      scalarArrayPairing A q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [hf', Pi.add_apply, Pi.zero_apply] using congrFun (hjac q) (1 : Fin 2)

/-- Carry out the scalar rank normalization while retaining both Jacobi equations. -/
theorem exists_rankAtLeast_jointTwoScalarChart {G : FiniteGrp.{0}} {d k s : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralThirdLayerFourScalarRankAtLeast s G) :
    ∃ (r : Fin (d + 1)) (_ : s ≤ r.val) (hrk : r.val ≤ k),
      HasCentralThirdLayerFourScalarRankAtLeast r.val G ∧
        HasJointTwoScalarChart d hrk (fun _ => True) G := by
  obtain ⟨hcent, e, c, hc, hr⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, hdia⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hr' : s ≤ r := by rwa [hrank]
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (eW a) := by
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact hdia i a
  obtain ⟨C, _, hC, hChart⟩ :=
    exists_centralThirdLayer_diagonalJointChart_of_coordinates hrk bV.equivFun eW hcent e c hc hdiag
  exact ⟨⟨r, Nat.lt_succ_of_le hrd⟩, hr', hrk, ⟨hcent, e, c, hc, hrank.le⟩, C, hC, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_rankAtLeast_jointTwoScalarChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankAtLeast_jointTwoScalarChart
