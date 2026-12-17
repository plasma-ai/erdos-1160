module

public import Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
public import Erdos1160.HigmanCentralElementaryThirdLayerJointChart

import all Erdos1160.HigmanJacobiExteriorColumn
import all Erdos1160.TwoGroupSmallThirdLayer

/-! # Exterior charts at maximum scalar rank two for order-32 third layers -/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The first scalar projection has rank two, and its kernel does not contain
all the action information of the central elementary third layer. -/
def HasCentralThirdLayerThirtyTwoRankTwoExterior (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : CentralElementaryThirdLayerCoordinates 4 G) (c : CentralElementaryThirdLayerPairing 4 G),
      RepresentsCentralElementaryThirdLayerPairing e c ∧
      Module.finrank 𝔽₂ (c.compr₂ (LinearMap.proj 0)).flip.range = 2 ∧
      (∀ a : (Fin 5 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ a).flip.range ≤ 2) ∧
      ¬ (c.compr₂ (LinearMap.proj 0)).ker ≤ c.ker

/-- Every scalar action has rank at most two, and one action uses a column
outside the two columns occupied by the first diagonal action. -/
def HasThirtyTwoRankTwoExteriorActions {d k : ℕ} (A : Fin 4 → Fin d → Fin k → 𝔽₂) : Prop :=
  (∀ l, HasBinaryArrayRankAtMost 2 (A l)) ∧
    ∃ (l : Fin 4) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A l i j = 1

/-- A group in the exterior branch admits an actual chart with an exterior column. -/
theorem thirtyTwoMaximumScalarRankTwo_exterior_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerThirtyTwoRankTwoExterior G) :
    ∃ d k : ℕ, d + k + 5 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k,
      HasJointScalarChart d hk HasThirtyTwoRankTwoExteriorActions G := by
  obtain ⟨hcent, e, c, hc, hrank, hcap, hbad⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let d := Group.rank G
  let k := n - d - 5
  have hK : Nat.card K = 2 ^ 5 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 5 → 𝔽₂) = 2 ^ 5
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdn : d + 5 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (5 + k) + d = n := by dsimp only [k]; omega
  have hG' : Nat.card G = 2 ^ ((5 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨s, hrd, hrk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs' : s = 2 := hs.trans hrank
  clear hs
  subst s
  let v := bV.equivFun
  have hv (i : Fin d) : v.symm (Pi.single i 1) = bV i := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, v, Module.Basis.equivFun_self, eq_comm]
  have hDiag (i : Fin d) (y : W) :
      c y (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w y) := by
    rw [hv]
    exact hb i y
  obtain ⟨C, hA, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  have hAct₀ (i : Fin d) (j : Fin k) : C.action i j 0 = diagonalCommutatorPairing hrk i (Pi.single j 1) := by
    rw [hA, hDiag, LinearEquiv.apply_symm_apply]
  have hL (s : Fin 5) (i : Fin d) (y : Fin k → 𝔽₂) :
      scalarArrayPairing (fun a b => C.action a b s) i y = c (w.symm y) (v.symm (Pi.single i 1)) s := by
    let L := (LinearMap.proj s).comp ((c.flip (v.symm (Pi.single i 1))).comp w.symm.toLinearMap)
    change scalarArrayPairing (fun a b => C.action a b s) i y = L y
    apply LinearMap.congr_fun _ y
    apply (Pi.basisFun 𝔽₂ (Fin k)).ext
    intro j
    rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
    exact congrFun (hA i j) s
  have hOther (s : Fin 5) :
      jacobiCoefficientMap (scalarArrayPairing (fun a b => C.action a b s)) (fun p => (C.coeff p).1) = 0 := by
    funext q
    change scalarArrayPairing (fun a b => C.action a b s) q.val.1
        (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) q.val.2.2
        (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [hL, Pi.add_apply, Pi.zero_apply] using congrFun (hJac q) s
  have hfirst : scalarArrayPairing (fun a b => C.action a b 0) = diagonalCommutatorPairing hrk := by
    funext i
    apply LinearMap.ext
    intro y
    rw [hL, hDiag, LinearEquiv.apply_symm_apply]
  have hDiagJac : jacobiCoefficientMap (diagonalCommutatorPairing hrk) (fun p => (C.coeff p).1) = 0 := by
    rw [← hfirst]
    exact hOther 0
  let A (l : Fin 4) (i : Fin d) (j : Fin k) := C.action i j l.succ
  have hLow (l : Fin 4) : HasBinaryArrayRankAtMost 2 (A l) := by
    have he : A l = fun i j => (c.compr₂ (LinearMap.proj l.succ)).flip
        (v.symm (Pi.single i 1)) (w.symm (Pi.single j 1)) :=
      funext fun i => funext fun j => congrFun (hA i j) l.succ
    rw [he]
    exact hasBinaryArrayRankAtMost_of_pairing 2 _ (hcap (LinearMap.proj l.succ)) _ _
  have hExt : ∃ (l : Fin 4) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A l i j = 1 := by
    by_contra hn
    apply hbad
    intro y hy
    have hhead (j : Fin 2) : w y (Fin.castLE hrk j) = 0 := by
      have hz := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (v.symm (Pi.single (Fin.castLE hrd j) 1))
      change c y (v.symm (Pi.single (Fin.castLE hrd j) 1)) 0 = 0 at hz
      rw [hDiag] at hz
      have he : (⟨j.val, j.isLt.trans_le hrk⟩ : Fin k) = Fin.castLE hrk j := Fin.ext rfl
      simpa [diagonalCommutatorPairing, j.isLt, he] using hz
    have hcol (j : Fin k) (hj : 2 ≤ j.val) : c (w.symm (Pi.single j 1)) = 0 := by
      apply bV.ext
      intro i
      rw [← hv]
      funext a
      refine Fin.cases ?_ (fun l => ?_) a
      · rw [hDiag, LinearEquiv.apply_symm_apply]
        exact diagonalCommutatorPairing_single_eq_zero_of_exterior hrk i j hj 1
      · have h01 : ∀ a : 𝔽₂, a = 0 ∨ a = 1 := by decide
        change c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1)) l.succ = 0
        rw [← congrFun (hA i j) l.succ]
        exact (h01 _).resolve_right (fun ha => hn ⟨l, i, j, hj, ha⟩)
    have hsum : (∑ j, w y j • w.symm (Pi.single j 1)) = y := by
      apply w.injective
      rw [map_sum]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun 𝔽₂ (Fin k)).sum_repr (w y)
    apply LinearMap.mem_ker.mpr
    rw [← hsum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    by_cases hj : 2 ≤ j.val
    · rw [hcol j hj, smul_zero]
    · let q : Fin 2 := ⟨j.val, Nat.lt_of_not_ge hj⟩
      have he : Fin.castLE hrk q = j := Fin.ext rfl
      rw [← he, hhead q, zero_smul]
  exact ⟨d, k, by omega, hrd, hrk, C, ⟨⟨hAct₀, hDiagJac⟩, ⟨hLow, hExt⟩, fun l => hOther l.succ⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoMaximumScalarRankTwo_exterior_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoMaximumScalarRankTwo_exterior_chart_cover
