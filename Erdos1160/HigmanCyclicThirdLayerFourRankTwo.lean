module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanCyclicThirdLayerFourProfiles
public import Erdos1160.HigmanCyclicThirdLayerDiagonalChart
public import Erdos1160.HigmanCyclicThirdLayerLowRankChartEffective

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.CyclicThirdLayerPairing
import Erdos1160.HigmanJacobiRankTwoStrictBasis

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem exists_rankTwoStrictCyclicThirdLayerChart {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralCyclicThirdLayerFourRankTwo G) :
    2 ≤ d ∧ ∃ (hk' : 2 ≤ k) (j : Fin k), (j.val = 0 ∨ j.val = 2) ∧
      HasCyclicRankTwoStrictChart d hk' j G := by
  obtain ⟨hcent, e, c, hc, hr⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨τ, hτ, _, hzero⟩ := exists_cyclicThirdLayer_square_parity hcent
    (fun x y => commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl x y) e
  obtain ⟨hk₂, bV, eW, j, hd₂, hj, hτW, hrow⟩ :=
    exists_diagonal_rankTwo_bases_for_strictFunctional c.flip τ hτ hd hk hr
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) = diagonalCommutatorPairing hk₂ i (eW a) := by
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact hrow i a
  obtain ⟨C, hC, hJac, hLifts, hChart⟩ :=
    exists_cyclicThirdLayer_diagonalChart_of_coordinates hk₂ bV.equivFun eW hcent e c hc hdiag
  refine ⟨hd₂, hk₂, j, hj, C, ⟨fun i l => congrFun (congrFun hC i) l, hJac, ?_⟩, hChart⟩
  intro p hp
  obtain ⟨x, y, hlift⟩ := hLifts p hp
  have h := hzero x y
  rw [hτW, ← hlift] at h
  exact h

/-- The cyclic rank-two group admits a low-rank chart with
the two quotient dimensions constrained by its order. -/
theorem exists_lowRankCyclicThirdLayerChart_of_rankTwo {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralCyclicThirdLayerFourRankTwo G) :
    ∃ d k : ℕ, d + k + 2 = n ∧ 2 ≤ d ∧ 2 ≤ k ∧ HasLowRankCyclicThirdLayerChart d k G := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := card_thirdLayer_of_cyclicFour h.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨hd₂, hk₂, j, hj, hc⟩ := exists_rankTwoStrictCyclicThirdLayerChart hv hw h
  exact ⟨d, k, by omega, hd₂, hk₂, hk₂, Or.inr ⟨j, hj, hc⟩⟩

/-- At fixed quotient dimensions the cyclic rank-two count charges only
the index for the square parity coordinate. -/
theorem gWith_centralCyclicThirdLayerFourRankTwo_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (fun G => Group.rank G = d ∧ HasCentralCyclicThirdLayerFourRankTwo G) (2 ^ ((2 + k) + d)) ≤
      k * 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  classical
  let n := 2 ^ ((2 + k) + d)
  let I := {j : Fin k // j.val = 0 ∨ j.val = 2}
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralCyclicThirdLayerFourRankTwo G
  let Q (j : I) := HasCyclicRankTwoStrictChart d hk j.val
  let B := 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2)
  have hcover (G : FiniteGrp.{0}) (hcard : Nat.card G = n) (h : P G) : ∃ j, Q j G := by
    have hK := card_thirdLayer_of_cyclicFour h.2.2.choose
    obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hcard h.1 hK
    obtain ⟨_, _, j, hj, hc⟩ := exists_rankTwoStrictCyclicThirdLayerChart hv hw h.2
    exact ⟨⟨j, hj⟩, hc⟩
  have hI : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin k) Subtype.val_injective).trans_eq (Fintype.card_fin k)
  calc
    _ ≤ ∑ j, gWith (Q j) n := gWith_le_sum_of_order_cover Q hcover
    _ ≤ ∑ _j : I, B := Finset.sum_le_sum fun j _ =>
      gWith_cyclicRankTwoStrictChart_le hd hk j.val j.property
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralCyclicThirdLayerFourRankTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralCyclicThirdLayerFourRankTwo_le
