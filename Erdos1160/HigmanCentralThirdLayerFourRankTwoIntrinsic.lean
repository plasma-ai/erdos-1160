module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanCentralThirdLayerFourRankTwoCount

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A central elementary third layer of order four with binary coordinates in
which the first scalar rank is two and the second is at most two. -/
def HasCentralThirdLayerFourRankTwo (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  K ≤ center G ∧
    ∃ (e : K ≃* Multiplicative (Fin 2 → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) ∧
      Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = 2 ∧
      Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 1)).flip.range ≤ 2

private theorem rank_bounds_and_rankTwoChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralThirdLayerFourRankTwo G) :
    2 ≤ d ∧ ∃ hk' : 2 ≤ k, HasRankTwoFourChart d hk' G := by
  obtain ⟨hcent, e, c, hc, hr0, hr1⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, hdia⟩ :=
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
  obtain ⟨C, hActions, hC, hJac, hChart⟩ :=
    exists_centralThirdLayer_diagonalChart_with_action_of_coordinates 0 hrk bV.equivFun eW hcent e c hc hdiag
  let f := (c.compr₂ (LinearMap.proj 1)).flip
  let x (i : Fin d) := bV.equivFun.symm (Pi.single i 1)
  let y (j : Fin k) := eW.symm (Pi.single j 1)
  have hmatch : (fun i j => C.action i j 1) = fun i j => f (x i) (y j) := by
    funext i j
    exact congrFun (hActions i j) 1
  have hsecond : HasBinaryArrayRankAtMostTwo (fun i j => C.action i j 1) := by
    rw [hmatch]
    exact hasBinaryArrayRankAtMostTwo_of_pairing f hr1 x y
  exact ⟨hrd, hrk, C, ⟨⟨hC, hJac⟩, hsecond⟩, hChart⟩

/-- This profile has at least two generators and two second-layer dimensions. -/
theorem rank_bounds_of_centralThirdLayerFourRankTwo {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerFourRankTwo G) :
    2 ≤ Group.rank G ∧ Group.rank G + 4 ≤ n := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := thirdLayer_card_of_two_coordinates h.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨h2d, h2k, _⟩ := rank_bounds_and_rankTwoChart_of_pairing hv hw h
  exact ⟨h2d, by omega⟩

/-- Count the actual groups with a scalar pairing of rank two and the other
scalar pairing of rank at most two using the Jacobi-projected charts. -/
theorem gWith_centralThirdLayerFourRankTwo_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourRankTwo G) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k + 2 * (d + k) - (d - 2) ^ 2) := by
  let n := 2 ^ ((2 + k) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralThirdLayerFourRankTwo G
  have hcover : classesWith P n ⊆ classesWith (HasRankTwoFourChart d hk) n := by
    rintro _ ⟨G, ⟨hcard, hRank, hp⟩, rfl⟩
    have hK := thirdLayer_card_of_two_coordinates hp.2.choose
    obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hcard hRank hK
    obtain ⟨_, _, hChart⟩ := rank_bounds_and_rankTwoChart_of_pairing hv hw hp
    exact ⟨G, ⟨hcard, hChart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_rankTwoFourChart_le hd hk)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourRankTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourRankTwo_le
