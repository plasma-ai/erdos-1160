module

public import Erdos1160.HigmanCentralThirdLayerFourJointChart
public import Erdos1160.HigmanJointRankTwoFourCount
public import Erdos1160.TwoGroupFiniteRankTwoFourRows

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The order-four rank-two family in the first five finite rows
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

private theorem has_jointRankTwoFourChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hk' : 2 ≤ k) (h : HasCentralThirdLayerFourRankTwo G) :
    HasJointTwoScalarChart d hk' HasBinaryArrayRankAtMostTwo G := by
  obtain ⟨hcent, e, c, hc, hr0, hr1⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, _, hrk, hrank, bV, eW, hdia⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hr : r = 2 := hrank.trans hr0
  clear hrank hr0
  subst r
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (eW a) := by
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact hdia i a
  obtain ⟨C, hActions, hJoint, hChart⟩ :=
    exists_centralThirdLayer_diagonalJointChart_of_coordinates hrk bV.equivFun eW hcent e c hc hdiag
  let f := (c.compr₂ (LinearMap.proj 1)).flip
  let x (i : Fin d) := bV.equivFun.symm (Pi.single i 1)
  let y (j : Fin k) := eW.symm (Pi.single j 1)
  have hmatch : (fun i j => C.action i j 1) = fun i j => f (x i) (y j) := by
    funext i j
    exact congrFun (hActions i j) 1
  have hsecond : HasBinaryArrayRankAtMostTwo (fun i j => C.action i j 1) := by
    rw [hmatch]
    exact hasBinaryArrayRankAtMostTwo_of_pairing f hr1 x y
  exact ⟨C, ⟨hJoint.1, hsecond, hJoint.2.2⟩, hChart⟩

/-- The fixed-profile rank-two count retains the Jacobi equations for both
scalar actions. -/
theorem gWith_centralThirdLayerFourRankTwo_le_joint {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    let D := d * (d + 1) / 2
    let S := d.choose 3 - (d - 2).choose 3
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourRankTwo G) (2 ^ ((2 + k) + d)) ≤
      2 ^ (k * D - S - (d - 1).choose 2 + 2 * D + 2 * k + 2 * (d + k)) +
      2 ^ (k * D - S - 2 * (d - 3) + 2 * D + 2 * k + d * 2) +
      2 ^ (k * D - S + 2 * D + 2 * k + 4) := by
  dsimp only
  refine (gWith_le_of_order_cover (Q := HasJointTwoScalarChart d hk HasBinaryArrayRankAtMostTwo) ?_).trans
    (gWith_jointRankTwoFourChart_le hd hk)
  rintro G hG ⟨hRank, hp⟩
  have hK := thirdLayer_card_of_two_coordinates hp.2.choose
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG hRank hK
  exact has_jointRankTwoFourChart_of_pairing hv hw hk hp

/-- The order-four rank-two family fits rows 47 through 51 with fifteen bits in reserve. -/
theorem central_thirdLayer_four_rankTwo_classes_le_row_budget (n : ℕ)
    (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasCentralThirdLayerFourRankTwo (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 15) :=
  central_thirdLayer_four_rankTwo_classes_le_row_budget_of_profile n hn hn'
    (fun hd hk => gWith_centralThirdLayerFourRankTwo_le_joint hd hk)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_thirdLayer_four_rankTwo_classes_le_row_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_thirdLayer_four_rankTwo_classes_le_row_budget
