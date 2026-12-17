module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanCyclicThirdLayerFourProfiles
public import Erdos1160.HigmanCyclicThirdLayerDiagonalChart
public import Erdos1160.HigmanCyclicThirdLayerJacobiCount

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem rank_bounds_and_chart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralCyclicThirdLayerFourLargeRank G) :
    3 ≤ d ∧ 3 ≤ k ∧ HasLargeRankCyclicThirdLayerChart d k G := by
  obtain ⟨hcent, e, c, hc, hr⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, hdia⟩ :=
    exists_diagonalCommutatorPairing_bases c.flip hd hk
  have hr' : 3 ≤ r := by rwa [hrank]
  have hdiag (i : Fin d) (a : W) :
      c a (bV.equivFun.symm (Pi.single i 1)) = diagonalCommutatorPairing hrk i (eW a) := by
    have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
      apply bV.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    rw [hb]
    exact hdia i a
  obtain ⟨C, hC, hJac, _, hChart⟩ :=
    exists_cyclicThirdLayer_diagonalChart_of_coordinates hrk bV.equivFun eW hcent e c hc hdiag
  exact ⟨hr'.trans hrd, hr'.trans hrk, ⟨⟨r, Nat.lt_succ_of_le hrd⟩, hr', hrk⟩, C, ⟨hC, hJac⟩, hChart⟩

/-- The actual large-rank cyclic groups admit a chart with at least three
coordinates in both binary quotient layers. -/
theorem exists_largeRankCyclicThirdLayerChart_of_order {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralCyclicThirdLayerFourLargeRank G) :
    ∃ d k : ℕ, d + k + 2 = n ∧ 3 ≤ d ∧ 3 ≤ k ∧ HasLargeRankCyclicThirdLayerChart d k G := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := card_thirdLayer_of_cyclicFour h.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨h3d, h3k, hc⟩ := rank_bounds_and_chart_of_pairing hv hw h
  exact ⟨d, k, by omega, h3d, h3k, hc⟩

/-- The cyclic rank-three profile has a fixed action in each normalized
rank chart and a quadratic saving in the second-layer coefficients. -/
theorem gWith_centralCyclicThirdLayerFourLargeRank_le (d k : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralCyclicThirdLayerFourLargeRank G) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k -
        (d.choose 3 - (d - 3).choose 3)) := by
  let n := 2 ^ ((2 + k) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralCyclicThirdLayerFourLargeRank G
  have hcover : classesWith P n ⊆ classesWith (HasLargeRankCyclicThirdLayerChart d k) n := by
    rintro _ ⟨G, ⟨hcard, hRank, hp⟩, rfl⟩
    have hK := card_thirdLayer_of_cyclicFour hp.2.choose
    obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hcard hRank hK
    obtain ⟨_, _, hChart⟩ := rank_bounds_and_chart_of_pairing hd hk hp
    exact ⟨G, ⟨hcard, hChart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_largeRankCyclicThirdLayerChart_le d k)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralCyclicThirdLayerFourLargeRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralCyclicThirdLayerFourLargeRank_le
