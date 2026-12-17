module

public import Erdos1160.HigmanCentralThirdLayerEightMediumFinite

import Erdos1160.BinarySurjectionRangeCoordinates
import Erdos1160.HigmanJacobiDiagonal
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

private theorem exists_orderEightRankTwoChart {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c)
    (hr : Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = 2)
    (hcap : ∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 3) :
    2 ≤ d ∧ ∃ hk' : 2 ≤ k,
      HasJointThreeScalarChart d hk' (HasOrderEightExteriorActions 2) G ∨
      HasJointThreeScalarChart d hk' (HasOrderEightSupportedActions (min 6 d) 2) G := by
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hr₂ := hrank.trans hr
  clear hrank
  subst r
  let y (j : Fin k) := w.symm (Pi.single j 1)
  have hV (i : Fin d) : bV.equivFun.symm (Pi.single i 1) = bV i := by
    apply bV.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w a) := by
    rw [hV]
    exact hb i a
  obtain ⟨C, hA, hC, hChart⟩ :=
    exists_centralThirdLayer_diagonalJointEightChart_of_coordinates hrk bV.equivFun w hcent e c hc hdiag
  have hA' (i : Fin d) (j : Fin k) (l : Fin 3) : C.action i j l = c (y j) (bV i) l := by
    exact (congrFun (hA i j) l).trans (by rw [hV])
  have hLow (l : Fin 3) : HasBinaryArrayRankAtMost 3 (fun i j => C.action i j l) := by
    have he : (fun i j => C.action i j l) = fun i j => (c.compr₂ (LinearMap.proj l)).flip (bV i) (y j) :=
      funext fun i => funext fun j => hA' i j l
    rw [he]
    exact hasBinaryArrayRankAtMost_of_pairing 3 _ (hcap (LinearMap.proj l)) bV y
  refine ⟨hrd, hrk, ?_⟩
  rcases orderEightExteriorOrSupported (r := 2) (hLow 1) (hLow 2) with hExt | hSup
  · exact Or.inl ⟨C, ⟨hC.1, hExt, hC.2.2⟩, hChart⟩
  right
  have hz (j : Fin k) (hj : 2 ≤ j.val) (l : Fin 3) (x : V) : c (y j) x l = 0 := by
    have hzero : (LinearMap.proj l).comp (c (y j)) = 0 := by
      apply bV.ext
      intro i
      change c (y j) (bV i) l = 0
      fin_cases l
      · change c (y j) (bV i) 0 = 0
        rw [show c (y j) (bV i) 0 = diagonalCommutatorPairing hrk i (w (y j)) from hb i (y j)]
        rw [show w (y j) = Pi.single j 1 from w.apply_symm_apply _]
        by_cases hi : i.val < 2
        · have hne : (⟨i.val, hi.trans_le hrk⟩ : Fin k) ≠ j := by
            intro he
            have hval : i.val = j.val := congrArg Fin.val he
            omega
          simp [diagonalCommutatorPairing, hi, Pi.single_eq_of_ne hne]
        · simp [diagonalCommutatorPairing, hi]
      · change c (y j) (bV i) 1 = 0
        rw [← hA' i j 1]
        exact hSup.1 i j (Or.inr hj)
      · change c (y j) (bV i) 2 = 0
        rw [← hA' i j 2]
        exact hSup.2 i j (Or.inr hj)
    exact congrArg (fun L : V →ₗ[ZMod 2] ZMod 2 => L x) hzero
  let U := Fin 3 × Fin 2 → ZMod 2
  let f : V →ₗ[ZMod 2] U := LinearMap.pi fun t =>
    (LinearMap.proj t.1).comp (c (y (Fin.castLE hrk t.2)))
  let g : U →ₗ[ZMod 2] (Fin 2 → ZMod 2) := LinearMap.pi fun j => LinearMap.proj (0, j)
  have hfirst (x : V) (j : Fin 2) : g (f x) j = bV.equivFun x (Fin.castLE hrd j) := by
    have he : (LinearMap.proj j).comp (g.comp f) =
        (LinearMap.proj (Fin.castLE hrd j)).comp bV.equivFun.toLinearMap := by
      apply bV.ext
      intro i
      change c (y (Fin.castLE hrk j)) (bV i) 0 = bV.equivFun (bV i) (Fin.castLE hrd j)
      rw [show c (y (Fin.castLE hrk j)) (bV i) 0 =
        diagonalCommutatorPairing hrk i (w (y (Fin.castLE hrk j))) from hb i _]
      rw [show w (y (Fin.castLE hrk j)) = Pi.single (Fin.castLE hrk j) 1 from w.apply_symm_apply _]
      by_cases hi : i.val < 2
      · simp [diagonalCommutatorPairing, hi, Pi.single_apply, Fin.ext_iff, eq_comm]
      · have hne : i ≠ Fin.castLE hrd j := by
          intro hj
          have hval : i.val = j.val := congrArg Fin.val hj
          have := j.isLt
          omega
        simp [diagonalCommutatorPairing, hi, hne, Module.Basis.equivFun_self]
    exact congrArg (fun L : V →ₗ[ZMod 2] ZMod 2 => L x) he
  have hf : Function.Surjective (g.comp f) := by
    intro a
    let z (i : Fin d) : ZMod 2 := if hi : i.val < 2 then a ⟨i.val, hi⟩ else 0
    refine ⟨bV.equivFun.symm z, ?_⟩
    funext j
    change g (f (bV.equivFun.symm z)) j = a j
    rw [hfirst, LinearEquiv.apply_symm_apply]
    change (if hj : j.val < 2 then a ⟨j.val, hj⟩ else 0) = a j
    rw [dite_eq_left j.isLt]
  obtain ⟨s, hrs, hsd, v, hs, hv, htail⟩ :=
    exists_binary_coordinates_preserving_composed_surjection hd f g hf
  have hs₆ : s ≤ 6 := by
    rw [hs]
    apply (Submodule.finrank_le f.range).trans_eq
    change Module.finrank (ZMod 2) ((Fin 3 × Fin 2) → ZMod 2) = 6
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hDiag (i : Fin d) (a : W) :
      c a (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w a) := by
    have he : (c.compr₂ (LinearMap.proj 0)).flip (v.symm (Pi.single i 1)) =
        (diagonalCommutatorPairing hrk i).comp w.toLinearMap := by
      apply ((Pi.basisFun (ZMod 2) (Fin k)).map w.symm).ext
      intro j
      simp only [Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      change c (y j) (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (Pi.single j 1)
      by_cases hj : j.val < 2
      · let t : Fin 2 := ⟨j.val, hj⟩
        have ht : Fin.castLE hrk t = j := Fin.ext rfl
        have h := hv (v.symm (Pi.single i 1)) t
        change c (y (Fin.castLE hrk t)) (v.symm (Pi.single i 1)) 0 =
          v (v.symm (Pi.single i 1)) (Fin.castLE (hrs.trans hsd) t) at h
        rw [ht, LinearEquiv.apply_symm_apply] at h
        rw [h]
        by_cases hi : i.val < 2
        · simp [diagonalCommutatorPairing, hi, t, Pi.single_apply, Fin.ext_iff, eq_comm]
        · have hne : Fin.castLE (hrs.trans hsd) t ≠ i := by
            intro he
            have hval : j.val = i.val := congrArg Fin.val he
            omega
          simp [diagonalCommutatorPairing, hi, Pi.single_eq_of_ne hne]
      · rw [hz j (Nat.le_of_not_gt hj) 0]
        by_cases hi : i.val < 2
        · have hne : (⟨i.val, hi.trans_le hrk⟩ : Fin k) ≠ j := by
            intro he
            have hval : i.val = j.val := congrArg Fin.val he
            omega
          simp [diagonalCommutatorPairing, hi, Pi.single_eq_of_ne hne]
        · simp [diagonalCommutatorPairing, hi]
    exact congrArg (fun L : W →ₗ[ZMod 2] ZMod 2 => L a) he
  obtain ⟨C', hAnew, hCnew, hChartNew⟩ :=
    exists_centralThirdLayer_diagonalJointEightChart_of_coordinates hrk v w hcent e c hc hDiag
  have hnew (l : Fin 3) : HasBinaryArraySupport (min 6 d) 2 (fun i j => C'.action i j l) := by
    intro i j hij
    change C'.action i j l = 0
    rw [show C'.action i j l = c (y j) (v.symm (Pi.single i 1)) l from congrFun (hAnew i j) l]
    by_cases hj : j.val < 2
    · let t : Fin 2 := ⟨j.val, hj⟩
      have ht : Fin.castLE hrk t = j := Fin.ext rfl
      have hi : s ≤ i.val := (le_min hs₆ hsd).trans (hij.resolve_right (Nat.not_le_of_gt hj))
      have h := congrFun (htail i hi) (l, t)
      change c (y (Fin.castLE hrk t)) (v.symm (Pi.single i 1)) l = 0 at h
      rwa [ht] at h
    · exact hz j (Nat.le_of_not_gt hj) l _
  exact ⟨C', ⟨hCnew.1, ⟨hnew 1, hnew 2⟩, hCnew.2.2⟩, hChartNew⟩

/-- A group of scalar rank two has either an exterior action or a chart
whose other actions are supported in at most six rows and two columns. -/
theorem mediumScalarEightThirdLayer_rankTwo_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerEightMediumScalarRank 2 G) :
    ∃ d k : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k,
      HasJointThreeScalarChart d hk (HasOrderEightExteriorActions 2) G ∨
      HasJointThreeScalarChart d hk (HasOrderEightSupportedActions (min 6 d) 2) G := by
  obtain ⟨hcent, e, c, hc, hr, hcap⟩ := h
  obtain ⟨d, k, hdk, _, hd, hk⟩ := exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
  obtain ⟨h₂d, h₂k, hC⟩ := exists_orderEightRankTwoChart hd hk hcent e c hc hr hcap
  exact ⟨d, k, hdk, h₂d, h₂k, hC⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.mediumScalarEightThirdLayer_rankTwo_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.mediumScalarEightThirdLayer_rankTwo_chart_cover
