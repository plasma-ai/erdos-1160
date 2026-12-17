module

public import Erdos1160.HigmanCentralThirdLayerEightProfiles
public import Erdos1160.HigmanThirdLayerMediumScalarCount

import Erdos1160.HigmanCentralThirdLayerFourIntrinsic

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- The two quotient dimensions and the three third-layer bits add up
to the group order exponent. -/
theorem exists_eightLayer_dimensions_of_order {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (hK : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 3) :
    ∃ d k : ℕ, d + k + 3 = n ∧ d = Group.rank G ∧
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d ∧
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let d := Group.rank G
  let k := n - d - 3
  have hi : R.index = 2 ^ d :=
    index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hc : 2 ^ 3 ≤ Nat.card R := hK.symm.trans_le (Subgroup.card_le_of_le (exponentTwoLayer_le R))
  have hpow : 2 ^ (d + 3) ≤ 2 ^ n := by
    calc
      _ = 2 ^ 3 * R.index := by rw [pow_add, hi, mul_comm]
      _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hc
      _ = _ := R.card_mul_index.trans hG
  have hdn := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  have horder : (3 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((3 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  exact ⟨d, k, by omega, rfl, hv, hw⟩

private theorem exists_diagonal_eight_chart {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c) :
    ∃ (r : ℕ) (_ : r ≤ d) (hk' : r ≤ k),
      r = Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range ∧
      ∃ C : CentralThirdLayerRelatorData d k 3,
        DiagonalThreeScalarRelators hk' C ∧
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
  obtain ⟨C, hA, hA₀, hJac, hChart⟩ :=
    exists_centralThirdLayer_diagonalChart_with_action_of_coordinates 0 hrk bV.equivFun eW hcent e c hc hdiag
  refine ⟨r, hrd, hrk, hrank, C, ⟨hA₀, hJac⟩, ?_, hChart⟩
  intro l s hs
  let x (i : Fin d) := bV.equivFun.symm (Pi.single i 1)
  let y (j : Fin k) := eW.symm (Pi.single j 1)
  have he : (fun i j => C.action i j l) = fun i j => (c.compr₂ (LinearMap.proj l)).flip (x i) (y j) := by
    funext i j
    exact congrFun (hA i j) l
  rw [he]
  exact hasBinaryArrayRankAtMost_of_pairing s _ hs x y

/-- A scalar rank at least four provides a normalized chart with at least
four coordinates in each upper layer. -/
theorem highScalarEightThirdLayer_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerEightHighScalar G) :
    ∃ d k : ℕ, d + k + 3 = n ∧ 4 ≤ d ∧ 4 ≤ k ∧ HasHighRankThreeScalarChart d k G := by
  obtain ⟨hcent, e, c, hc, hr⟩ := h
  obtain ⟨d, k, hdk, _, hd, hk⟩ := exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
  obtain ⟨r, hrd, hrk, hrank, C, hC, _, hChart⟩ := exists_diagonal_eight_chart hd hk hcent e c hc
  have hr' : 4 ≤ r := by rwa [hrank]
  exact ⟨d, k, hdk, hr'.trans hrd, hr'.trans hrk, r, hr', hrd, hrk, C, hC, hChart⟩

/-- A scalar rank two or three gives a normalized chart with both other
action arrays of rank at most three. -/
theorem mediumScalarEightThirdLayer_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerEightMediumScalar G) :
    ∃ d k : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ 2 ≤ k ∧ HasMediumRankThreeScalarChart d k G := by
  obtain ⟨hcent, e, c, hc, hr, hcap⟩ := h
  obtain ⟨d, k, hdk, _, hd, hk⟩ := exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
  obtain ⟨r, hrd, hrk, hrank, C, hC, hLow, hChart⟩ := exists_diagonal_eight_chart hd hk hcent e c hc
  have hr' : 2 ≤ r := by rwa [hrank]
  have hr₃ : r ≤ 3 := by rw [hrank]; exact hcap (LinearMap.proj 0)
  exact ⟨d, k, hdk, hr'.trans hrd, hr'.trans hrk, r, hr', hr₃, hrd, hrk, C,
    ⟨hC, hLow 1 3 (hcap (LinearMap.proj 1)), hLow 2 3 (hcap (LinearMap.proj 2))⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.mediumScalarEightThirdLayer_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.mediumScalarEightThirdLayer_chart_cover
