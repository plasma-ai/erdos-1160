module

public import Erdos1160.HigmanThirdLayerIntrinsicRank
public import Erdos1160.ExponentTwoLayerBranching
public import Erdos1160.RankTwoGroup

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A scalar realization of the third-layer commutator pairing has rank at least two. -/
def HasLargeThirdLayerPairing (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  ∃ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
    (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) ∧
    2 ≤ Module.finrank (ZMod 2) c.flip.range

/-- The dimensions of the two elementary quotients at order `2^((k+1)+d)`
are `d` and `k` when the group has generating rank `d` and third layer of order two. -/
theorem thirdLayer_dimensions_of_rank_order {G : Type*} [Group G] [Finite G] {d k : ℕ}
    (hcard : Nat.card G = 2 ^ ((k + 1) + d)) (hr : Group.rank G = d)
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d ∧
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hidx : R.index = 2 ^ d := by
    rw [index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hcard), hr]
  have hd := exponentTwoLayer_relIndex (⊤ : Subgroup G)
  rw [relIndex_top_right, hidx] at hd
  have hRcard : Nat.card R = 2 ^ (k + 1) := by
    have h := R.card_mul_index
    rw [hidx, hcard, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) h
  have hrel : K.relIndex R = 2 ^ k := by
    have h := K.relIndex_mul_card R
    rw [inf_eq_left.mpr (exponentTwoLayer_le R), hP3, hRcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h
  have hk := exponentTwoLayer_relIndex R
  rw [hrel] at hk
  exact ⟨Nat.pow_right_injective (by decide : 1 < 2) hd.symm,
    Nat.pow_right_injective (by decide : 1 < 2) hk.symm⟩

/-- Count actual groups with generating rank `d` and a third-layer pairing of
rank at least two by their diagonal Jacobi relator data. -/
theorem gWith_largeThirdLayerPairing_le (d k : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasLargeThirdLayerPairing G) (2 ^ ((k + 1) + d)) ≤
      (d + 1) * 2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2) := by
  let n := 2 ^ ((k + 1) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasLargeThirdLayerPairing G
  have hcover : classesWith P n ⊆ classesWith (HasLargeRankJacobiChart d k) n := by
    rintro _ ⟨G, ⟨hcard, hRank, e, c, hc, hRankTwo⟩, rfl⟩
    have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
    obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_rank_order hcard hRank hP3
    exact ⟨G, ⟨hcard, has_largeRankJacobiChart_of_pairing hd hk e c hc hRankTwo⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_largeRankJacobiChart_le d k)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeThirdLayerPairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeThirdLayerPairing_le
