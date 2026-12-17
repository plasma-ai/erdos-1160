module

public import Erdos1160.HigmanCentralThirdLayerSixteenActionCount
public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic
public import Erdos1160.HigmanCentralThirdLayerSixteenExterior
public import Erdos1160.HigmanCentralThirdLayerSixteenSupportedIntrinsic

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import all Erdos1160.HigmanCentralThirdLayerSixteenSupportedIntrinsic
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# Joint charts at a specified maximum scalar rank for a third layer of order sixteen
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The third layer is central elementary of order sixteen, and the mixed
pairing has maximum scalar rank r. -/
def HasCentralThirdLayerSixteenMaximumScalarRank (r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G)
      (l : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂),
      RepresentsSixteenLayerPairing e c ∧ Module.finrank 𝔽₂ (c.compr₂ l).flip.range = r ∧
      ∀ a : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ a).flip.range ≤ r

private theorem maximumScalarSixteen_first_coordinate {G : FiniteGrp.{0}} {r : ℕ}
    (h : HasCentralThirdLayerSixteenMaximumScalarRank r G) :
    exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
      ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G),
        RepresentsSixteenLayerPairing e c ∧
        Module.finrank 𝔽₂ (c.compr₂ (LinearMap.proj 0)).flip.range = r ∧
        ∀ l : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ l).flip.range ≤ r := by
  obtain ⟨hcent, e, c, l, hc, hr, hcap⟩ := h
  by_cases hr₀ : r = 0
  · rw [hr₀] at hcap ⊢
    exact ⟨hcent, e, c, hc, Nat.eq_zero_of_le_zero (hcap (LinearMap.proj 0)), hcap⟩
  let B := Fin 4 → 𝔽₂
  have hln : l ≠ 0 := by
    rintro rfl
    have hz : (c.compr₂ (0 : B →ₗ[𝔽₂] 𝔽₂)).flip = 0 := by
      ext x y
      rfl
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    exact hr₀ hr.symm
  let A : B →ₗ[𝔽₂] (Fin 1 → 𝔽₂) := LinearMap.pi (fun _ => l)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨x, hx⟩ := exists_binary_evaluation_one l hln
    refine ⟨f 0 • x, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    change l (f 0 • x) = f j
    simp [hj, hx]
  have hd : Module.finrank 𝔽₂ B = 4 := by simp [B]
  obtain ⟨h₁, u, hu⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨hcent, e', c', ?_, ?_, ?_⟩
  · intro y x
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (g : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let w (a : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (w y) (v x)))))) : G) = ⁅(y : G), x⁆
    rw [LinearEquiv.symm_apply_apply]
    exact hc y x
  · have he : c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (hu (c x y) 0).symm
    rwa [he]
  · intro a
    have he : c'.compr₂ a = c.compr₂ (a.comp u.toLinearMap) := rfl
    rw [he]
    exact hcap _

/-- An actual group in the maximum scalar rank family has a joint chart
with diagonal first action, all four Jacobi equations, and the original
rank cap on the three additional actions. -/
private theorem sixteenMaximumScalarRank_joint_chart_cover_with_support {G : FiniteGrp.{0}} {n r : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenMaximumScalarRank r G) :
    ∃ d k : ℕ, d + k + 4 = n ∧ d = Group.rank G ∧ r ≤ d ∧
      ∃ (hk : r ≤ k) (C : CentralThirdLayerRelatorData d k 4),
        SixteenJointRelators hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)) C ∧
        Nonempty (CentralThirdLayerChart C G) ∧
        (r = 2 → HasSixteenSupportedActions r (fun l i j => C.action i j l.succ) →
          HasCentralThirdLayerSixteenRankTwoSupported G) := by
  obtain ⟨hcent, e, c, hc, hrank, hcap⟩ := maximumScalarSixteen_first_coordinate h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let d := Group.rank G
  let k := n - d - 4
  have hK : Nat.card K = 2 ^ 4 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 4 → 𝔽₂) = 2 ^ 4
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdn : d + 4 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (4 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((4 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨s, hrd, hrk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs' : s = r := hs.trans hrank
  clear hs
  subst s
  let v := bV.equivFun
  let P := c.flip.compl₁₂ v.symm.toLinearMap w.symm.toLinearMap
  have hvi (i : Fin d) : v.symm (Pi.single i 1) = bV i := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, v, Module.Basis.equivFun_self, eq_comm]
  have hP (i : Fin d) (y : Fin k → 𝔽₂) :
      P (Pi.single i 1) y 0 = diagonalCommutatorPairing hrk i y := by
    change c (w.symm y) (v.symm (Pi.single i 1)) 0 = _
    rw [hvi, show c (w.symm y) (bV i) 0 = diagonalCommutatorPairing hrk i (w (w.symm y)) from hb i _,
      LinearEquiv.apply_symm_apply]
  obtain ⟨C, hA, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  have hAct (i : Fin d) (j : Fin k) : C.action i j = P (Pi.single i 1) (Pi.single j 1) := hA i j
  have hAct₀ (i : Fin d) (j : Fin k) :
      C.action i j 0 = diagonalCommutatorPairing hrk i (Pi.single j 1) :=
    (congrFun (hAct i j) 0).trans (hP i _)
  have hLow (s : Fin 3) : HasBinaryArrayRankAtMost r (fun a b => C.action a b s.succ) := by
    have he : (fun a b => C.action a b s.succ) =
        fun a b => (c.compr₂ (LinearMap.proj s.succ)).flip (v.symm (Pi.single a 1)) (w.symm (Pi.single b 1)) :=
      funext fun a => funext fun b => congrFun (hA a b) s.succ
    rw [he]
    exact hasBinaryArrayRankAtMost_of_pairing r _ (hcap (LinearMap.proj s.succ)) _ _
  have hL (s : Fin 4) (a : Fin d) :
      scalarArrayPairing (fun a b => C.action a b s) a =
        (LinearMap.proj s).comp (P (Pi.single a 1)) := by
    apply (Pi.basisFun 𝔽₂ (Fin k)).ext
    intro b
    rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
    exact congrFun (hAct a b) s
  have hOther (s : Fin 4) :
      jacobiCoefficientMap (scalarArrayPairing (fun a b => C.action a b s)) (fun p => (C.coeff p).1) = 0 := by
    have hf (a : Fin d) (x : Fin k → 𝔽₂) :
        scalarArrayPairing (fun a b => C.action a b s) a x = P (Pi.single a 1) x s :=
      LinearMap.congr_fun (hL s a) x
    funext t
    change scalarArrayPairing (fun a b => C.action a b s) t.val.1
        (C.coeff ⟨(t.val.2.1, t.val.2.2), t.property.2.le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) t.val.2.1
        (C.coeff ⟨(t.val.1, t.val.2.2), (t.property.1.trans t.property.2).le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) t.val.2.2
        (C.coeff ⟨(t.val.1, t.val.2.1), t.property.1.le⟩).1 = 0
    simpa only [hf, P, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      Pi.add_apply, Pi.zero_apply] using congrFun (hJac t) s
  have hfirst :
      scalarArrayPairing (fun a b => C.action a b 0) = diagonalCommutatorPairing hrk := by
    funext a
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (hL 0 a) x).trans (hP a x)
  have hDiagJac : jacobiCoefficientMap (diagonalCommutatorPairing hrk) (fun p => (C.coeff p).1) = 0 := by
    rw [← hfirst]
    exact hOther 0
  refine ⟨d, k, by omega, rfl, hrd, hrk, C, ⟨⟨hAct₀, hDiagJac⟩, hLow, fun l => hOther l.succ⟩, hChart, ?_⟩
  intro hr hSup
  refine ⟨hcent, e, c, hc, hrank.trans hr, ?_⟩
  intro y hy
  have hz (x : V) : c y x 0 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x
  have hLead (j : Fin r) : w y (Fin.castLE hrk j) = 0 := by
    have hj : (Fin.castLE hrd j).val < r := j.isLt
    have hb' := hb (Fin.castLE hrd j) y
    change c y (bV (Fin.castLE hrd j)) 0 = diagonalCommutatorPairing hrk (Fin.castLE hrd j) (w y) at hb'
    rw [hz, diagonalCommutatorPairing, dite_eq_left hj] at hb'
    exact hb'.symm
  apply LinearMap.mem_ker.mpr
  apply bV.ext
  intro i
  funext a
  refine Fin.cases (hz _) (fun l => ?_) a
  let L := (LinearMap.proj l.succ).comp (c.flip (bV i))
  have hL (j : Fin k) (hj : r ≤ j.val) : L (w.symm (Pi.single j 1)) = 0 := by
    change c (w.symm (Pi.single j 1)) (bV i) l.succ = 0
    rw [← hvi i]
    exact (congrFun (hA i j) l.succ).symm.trans (hSup l i j hj)
  exact scalar_eq_zero_of_supported_basis hrk w L hL y hLead

/-- An actual group in the maximum scalar rank family has a joint chart
with diagonal first action, all four Jacobi equations, and the original
rank cap on the three additional actions. -/
theorem sixteenMaximumScalarRank_joint_chart_cover {G : FiniteGrp.{0}} {n r : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenMaximumScalarRank r G) :
    ∃ d k : ℕ, d + k + 4 = n ∧ d = Group.rank G ∧ r ≤ d ∧
      ∃ hk : r ≤ k, HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)) G := by
  obtain ⟨d, k, hn, hd, hrd, hrk, C, hC, hChart, _⟩ := sixteenMaximumScalarRank_joint_chart_cover_with_support hG h
  exact ⟨d, k, hn, hd, hrd, hrk, C, hC, hChart⟩

/-- A maximum-rank-two group has either the intrinsic support condition or
an exterior chart with all three additional scalar actions of rank at most two. -/
theorem sixteenMaximumScalarRankTwo_supported_or_exterior_chart {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenMaximumScalarRank 2 G) :
    HasCentralThirdLayerSixteenRankTwoSupported G ∨
      ∃ d k : ℕ, d + k + 4 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G := by
  obtain ⟨d, k, hn, _, hd, hk, C, hC, hChart, hSup⟩ :=
    sixteenMaximumScalarRank_joint_chart_cover_with_support hG h
  let A (l : Fin 3) (i : Fin d) (j : Fin k) := C.action i j l.succ
  by_cases hA : HasSixteenSupportedActions 2 A
  · exact Or.inl (hSup rfl hA)
  · right
    have hExt : ∃ (l : Fin 3) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A l i j = 1 := by
      unfold HasSixteenSupportedActions at hA
      push Not at hA
      obtain ⟨l, i, j, hj, hz⟩ := hA
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact ⟨l, i, j, hj, (h01 (A l i j)).resolve_left hz⟩
    exact ⟨d, k, hn, hd, hk, C, ⟨hC.1.1, hC.1.2, ⟨hC.2.1, hExt⟩, hC.2.2⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenMaximumScalarRank_joint_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenMaximumScalarRank_joint_chart_cover
