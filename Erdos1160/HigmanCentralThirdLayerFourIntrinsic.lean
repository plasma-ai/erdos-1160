module

public import Erdos1160.HigmanCentralThirdLayerDiagonalChart
public import Erdos1160.HigmanThirdLayerTwoScalarCount
public import Erdos1160.HigmanJacobiDiagonal
public import Erdos1160.ExponentTwoLayerBranching
public import Erdos1160.RankTwoGroup

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A central elementary third layer of order four with a binary coordinate
in which the scalar commutator pairing meets the selected rank threshold. -/
def HasCentralThirdLayerFourScalarRankAtLeast (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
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
      s ≤ Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range

/-- A central elementary third layer of order four with a scalar pairing of rank at least three. -/
def HasCentralThirdLayerFourLargeScalar (G : FiniteGrp.{0}) : Prop :=
  HasCentralThirdLayerFourScalarRankAtLeast 3 G

/-- Two binary coordinates give a third layer of order four. -/
theorem thirdLayer_card_of_two_coordinates {G : Type*} [Group G]
    (e : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (Fin 2 → ZMod 2)) :
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 2 := by
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin 2 → ZMod 2) = 2 ^ 2
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The group order and generating rank determine the two quotient dimensions. -/
theorem thirdLayer_dimensions_of_order {G : Type*} [Group G] [Finite G] {d k t : ℕ}
    (hG : Nat.card G = 2 ^ ((t + k) + d)) (hd : Group.rank G = d)
    (hK : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ t) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d ∧
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hi : R.index = 2 ^ d :=
    (index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)).trans (congrArg (2 ^ ·) hd)
  have hR := R.card_mul_index
  rw [hi, hG, pow_add] at hR
  have hRc : Nat.card R = 2 ^ (t + k) := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hR
  have hKR := K.relIndex_mul_card R
  rw [inf_eq_left.mpr (exponentTwoLayer_le R), hK, hRc, add_comm t k, pow_add] at hKR
  have hj : K.relIndex R = 2 ^ k := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos t) hKR
  have hv := exponentTwoLayer_relIndex (⊤ : Subgroup G)
  rw [relIndex_top_right, hi] at hv
  have hw := exponentTwoLayer_relIndex R
  rw [hj] at hw
  exact ⟨Nat.pow_right_injective (by decide : 1 < 2) hv.symm,
    Nat.pow_right_injective (by decide : 1 < 2) hw.symm⟩

/-- A third layer of order four contributes at least two order-exponent bits. -/
theorem rank_add_two_le_of_thirdLayer {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n)
    (hK : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 2) :
    Group.rank G + 2 ≤ n := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hi : R.index = 2 ^ Group.rank G :=
    index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hc : 2 ^ 2 ≤ Nat.card R := hK.symm.trans_le (Subgroup.card_le_of_le (exponentTwoLayer_le R))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Group.rank G + 2) = 2 ^ 2 * R.index := by rw [pow_add, hi, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hc
    _ = 2 ^ n := R.card_mul_index.trans hG

private theorem rank_bounds_and_chart_of_pairing {G : FiniteGrp.{0}} {d k s : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralThirdLayerFourScalarRankAtLeast s G) :
    s ≤ d ∧ s ≤ k ∧ HasRankAtLeastTwoScalarChart d k s G := by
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
  obtain ⟨C, hC, hJac, hChart⟩ :=
    exists_centralThirdLayer_diagonalChart_of_coordinates 0 hrk bV.equivFun eW hcent e c hc hdiag
  let R' : ThirdLayerTwoScalarRankAtLeast d k s := ⟨⟨r, Nat.lt_succ_of_le hrd⟩, hr', hrk⟩
  exact ⟨hr'.trans hrd, hr'.trans hrk, R', C, ⟨hC, hJac⟩, hChart⟩

/-- The scalar pairing rank is bounded by both quotient dimensions. -/
theorem rank_bounds_of_centralThirdLayerFourScalarRankAtLeast {G : FiniteGrp.{0}} {n s : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerFourScalarRankAtLeast s G) :
    s ≤ Group.rank G ∧ Group.rank G + (s + 2) ≤ n := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := thirdLayer_card_of_two_coordinates h.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨h3d, h3k, _⟩ := rank_bounds_and_chart_of_pairing hv hw h
  exact ⟨h3d, by omega⟩

/-- The actual groups above the scalar rank threshold are counted by the
normalized chart with two central bits. -/
theorem gWith_centralThirdLayerFourScalarRankAtLeast_le (d k s : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourScalarRankAtLeast s G) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k -
        (d.choose 3 - (d - s).choose 3)) := by
  let n := 2 ^ ((2 + k) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralThirdLayerFourScalarRankAtLeast s G
  have hcover : classesWith P n ⊆ classesWith (HasRankAtLeastTwoScalarChart d k s) n := by
    rintro _ ⟨G, ⟨hcard, hRank, hp⟩, rfl⟩
    have hK := thirdLayer_card_of_two_coordinates hp.2.choose
    obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hcard hRank hK
    obtain ⟨_, _, hChart⟩ := rank_bounds_and_chart_of_pairing hd hk hp
    exact ⟨G, ⟨hcard, hChart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_rankAtLeastTwoScalarChart_le d k s)

/-- This profile has at least three generators and three second-layer dimensions. -/
theorem rank_bounds_of_centralThirdLayerFourLargeScalar {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerFourLargeScalar G) :
    3 ≤ Group.rank G ∧ Group.rank G + 5 ≤ n :=
  rank_bounds_of_centralThirdLayerFourScalarRankAtLeast hG h

/-- The large scalar rank profile admits the normalized chart with two central bits. -/
theorem gWith_centralThirdLayerFourLargeScalar_le (d k : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourLargeScalar G) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k -
        (d.choose 3 - (d - 3).choose 3)) :=
  gWith_centralThirdLayerFourScalarRankAtLeast_le d k 3

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le
