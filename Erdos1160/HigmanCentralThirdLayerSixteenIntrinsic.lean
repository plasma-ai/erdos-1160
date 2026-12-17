module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanThirdLayerFirstScalarCount

import Erdos1160.BinaryCoordinates
import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# The central elementary third layer of order sixteen with high scalar rank
-/

@[expose] public section

set_option autoImplicit false

open Subgroup Finset
open scoped commutatorElement

namespace Erdos1160.Higman

/-- Binary coordinates on the elementary third layer of order sixteen. -/
abbrev SixteenCentralCoordinates (G : Type*) [Group G] :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (Fin 4 → ZMod 2)

/-- The mixed pairing between the two upper quotients takes values in four bits. -/
abbrev SixteenLayerPairing (G : Type*) [Group G] :=
  ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) →ₗ[ZMod 2]
    ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] (Fin 4 → ZMod 2)

/-- The chosen pairing represents the group's mixed commutators. -/
def RepresentsSixteenLayerPairing {G : Type*} [Group G]
    (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let qV (x : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  ∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆

/-- Some scalar projection of the mixed pairing has rank at least seven. -/
def HasCentralThirdLayerSixteenHighScalar (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G) (l : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      RepresentsSixteenLayerPairing e c ∧ 7 ≤ Module.finrank (ZMod 2) (c.compr₂ l).flip.range

/-- Every central elementary third layer of order sixteen has a mixed pairing in binary coordinates. -/
theorem exists_sixteenLayer_pairing {G : Type*} [Group G] [Finite G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (hcard : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 16)
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1) :
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G), RepresentsSixteenLayerPairing e c := by
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  have hs (a : K) : a ^ 2 = 1 := Subtype.ext (hsq a a.property)
  obtain ⟨d, ⟨e⟩⟩ := finite_mulEquiv_binary_of_sq_eq_one hs
  have h : 2 ^ d = 16 := by
    rw [← Nat.card_fin d, ← Nat.card_zmod (n := 2), ← Nat.card_fun]
    exact (Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)).symm.trans hcard
  have hd : d = 4 := Nat.pow_right_injective (by decide : 1 < 2) h
  subst d
  obtain ⟨c, hc⟩ := exists_elementaryThirdLayer_commutator_pairing hcent e
  exact ⟨e, c, hc⟩

private theorem sixteen_projection_to_first_coordinate {G : Type*} [Group G]
    (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G) (hc : RepresentsSixteenLayerPairing e c)
    (l : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    ∃ (e' : SixteenCentralCoordinates G) (c' : SixteenLayerPairing G),
      RepresentsSixteenLayerPairing e' c' ∧ c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
  let U := Fin 4 → ZMod 2
  let A : U →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => l)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := exists_binary_evaluation_one l hl
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change l (f 0 • v) = f i
    simp [hv, hi]
  have hd : Module.finrank (ZMod 2) U = 4 := by simp [U]
  obtain ⟨hr, u, hu⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨e', c', ?_, ?_⟩
  · intro y x
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let qV (g : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let qW (a : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (qW y) (qV x)))))) : G) = ⁅(y : G), x⁆
    rw [LinearEquiv.symm_apply_apply]
    exact hc y x
  · apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact (hu (c a b) 0).symm

/-- The intrinsic mixed pairing provides a diagonal chart in every group
in the scalar rank-seven profile. -/
theorem highScalarSixteenThirdLayer_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenHighScalar G) :
    ∃ d k r : ℕ, d + k + 4 = n ∧ d = Group.rank G ∧ 7 ≤ r ∧ r ≤ d ∧
      ∃ hk : r ≤ k, HasDiagonalFirstScalarChart d 3 hk G := by
  obtain ⟨hcent, e₀, c₀, l, hc₀, hl⟩ := h
  have hl₀ : l ≠ 0 := by
    intro hzero
    rw [hzero] at hl
    have hz : (c₀.compr₂ (0 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2)).flip = 0 := by
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro b
      rfl
    rw [hz, LinearMap.range_zero, finrank_bot] at hl
    omega
  obtain ⟨e, c, hc, hcoord⟩ := sixteen_projection_to_first_coordinate e₀ c₀ hc₀ l hl₀
  have hK : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 4 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 4 → ZMod 2) = 2 ^ 4
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  let d := Group.rank G
  let k := n - d - 4
  have hdn : d + 4 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (4 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((4 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, hdia⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hr : 7 ≤ r := by rw [hrank, hcoord]; exact hl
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
  exact ⟨d, k, r, by omega, rfl, hr, hrd, hrk, C, ⟨hC, hJac⟩, hChart⟩

/-- The number of chart bits at scalar rank seven. -/
def centralThirdLayerSixteenRankSevenExponent (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 3 * d * k + 4 * k - (d.choose 3 - (d - 7).choose 3)

/-- The two rank choices contribute at most two factors of the order exponent plus one. -/
theorem gWith_highScalarSixteenThirdLayer_le_of_profile_bound (n E : ℕ)
    (hE : ∀ d k : ℕ, d + k + 4 = n → 7 ≤ d → 7 ≤ k → centralThirdLayerSixteenRankSevenExponent d k ≤ E) :
    gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) // 7 ≤ i.2.val ∧ i.2.val ≤ i.1.val ∧ i.1.val + i.2.val + 4 ≤ n}
  let Q (i : I) := HasDiagonalFirstScalarChart (k := n - i.val.1.val - 4) (r := i.val.2.val)
    i.val.1.val 3 (by have := i.property.2.2; omega)
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq ?_
    simp [pow_two]
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.1.val
    let k := n - d - 4
    have hr : 7 ≤ i.val.2.val := i.property.1
    have hrd : i.val.2.val ≤ d := i.property.2.1
    have hrk : i.val.2.val ≤ k := by have := i.property.2.2; dsimp [k, d]; omega
    have hdk : d + k + 4 = n := by have := i.property.2.2; dsimp [k, d]; omega
    have horder : (4 + k) + d = n := by omega
    have h := gWith_diagonalFirstScalarChart_le (t := 3) hrd hrk
    rw [horder] at h
    refine h.trans (Nat.pow_le_pow_right (by decide) (?_ : _ ≤ centralThirdLayerSixteenRankSevenExponent d k))
      |>.trans (Nat.pow_le_pow_right (by decide) (hE d k hdk (hr.trans hrd) (hr.trans hrk)))
    apply Nat.sub_le_sub_left
    apply Nat.sub_le_sub_left
    exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left hr d)
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, r, hdk, _, hr, hrd, hrk, hchart⟩ := highScalarSixteenThirdLayer_chart_cover hG h
      let i : I := ⟨(⟨d, by omega⟩, ⟨r, by omega⟩), hr, hrd, by
        change d + r + 4 ≤ n
        omega⟩
      have he : n - d - 4 = k := by omega
      exact ⟨i, by simpa only [Q, i, he] using hchart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.highScalarSixteenThirdLayer_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.highScalarSixteenThirdLayer_chart_cover

/-- info: 'Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_of_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highScalarSixteenThirdLayer_le_of_profile_bound
