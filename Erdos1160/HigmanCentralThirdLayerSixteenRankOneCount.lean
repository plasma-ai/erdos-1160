module

public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic
public import Erdos1160.HigmanCommonInputThirdLayerCount

import all Erdos1160.TwoGroupSmallThirdLayer
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.ThirdLayerCommonInputPencil

/-!
# Counting order-sixteen central third layers with scalar rank one
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The mixed pairing is nonzero and all its scalar projections have rank at most one. -/
def HasCentralThirdLayerSixteenRankOne (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G),
      RepresentsSixteenLayerPairing e c ∧ c ≠ 0 ∧
        ∀ ℓ : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).flip.range ≤ 1

/-- Every order-sixteen rank-one third-layer profile admits a chart with four
lower coordinates vanishing on each strict pair. -/
theorem sixteenRankOneThirdLayer_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenRankOne G) :
    ∃ d k : ℕ, d + k + 4 = n ∧ d = Group.rank G ∧ 1 ≤ d ∧
      ∃ hk : 4 ≤ k, HasCommonInputThirdLayerChart d 4 hk G := by
  obtain ⟨hcent, e, c, hc, hcne, hrank⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  let φ : Multiplicative (Fin 4 → 𝔽₂) →* G := K.subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  have hspan : Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) ≠ ⊥ := by
    intro hbot
    apply hcne
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have hm : c u v ∈ Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) :=
      Submodule.subset_span ⟨(u, v), rfl⟩
    rwa [hbot, Submodule.mem_bot] at hm
  obtain ⟨a, ha, b, hfac, _⟩ := thirdLayer_rankOne_pencil_common_input φ hφ c hc hrank hspan
  have hK : Nat.card K = 2 ^ 4 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 4 → 𝔽₂) = 2 ^ 4
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  let d := Group.rank G
  let k := n - d - 4
  have hdn : d + 4 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (4 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((4 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨hd₁, hk', hchart⟩ := exists_commonInputThirdLayerChart_of_pairing hd hk hcent e c a b hc ha hfac
  exact ⟨d, k, by omega, rfl, hd₁, hk', hchart⟩

/-- The exponent of the chart bound at fixed upper and lower dimensions. -/
def centralThirdLayerSixteenRankOneExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - 4 * (d - 1).choose 2 + 4 * D + 4 * k + 16

/-- At each order, one upper rank indexes the chart count for the entire family. -/
theorem gWith_centralThirdLayerSixteenRankOne_le_of_profile_bound (n E : ℕ)
    (hE : ∀ d k : ℕ, d + k + 4 = n → 1 ≤ d → 4 ≤ k →
      centralThirdLayerSixteenRankOneExponent d k ≤ E) :
    gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) ≤ (n + 1) * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) // 1 ≤ i.val ∧ i.val + 8 ≤ n}
  let Q (i : I) := HasCommonInputThirdLayerChart (k := n - i.val.val - 4) i.val.val 4
    (by have := i.property.2; omega)
  have hcover : gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
    apply gWith_le_sum_of_order_cover Q
    intro G hG h
    obtain ⟨d, k, hdk, _, hd, hk, hchart⟩ := sixteenRankOneThirdLayer_chart_cover hG h
    let i : I := ⟨⟨d, by omega⟩, hd, by change d + 8 ≤ n; omega⟩
    have he : n - d - 4 = k := by omega
    exact ⟨i, by simpa only [Q, i, he] using hchart⟩
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 4
    have hd : 1 ≤ d := i.property.1
    have hk : 4 ≤ k := by
      have := i.property.2
      dsimp [k, d]
      omega
    have hdk : d + k + 4 = n := by
      have := i.property.2
      dsimp [k, d]
      omega
    have horder : (4 + k) + d = n := by omega
    have hchart := gWith_commonInputThirdLayerChart_le hd hk
    rw [horder] at hchart
    exact hchart.trans (Nat.pow_le_pow_right (by decide) (hE d k hdk hd hk))
  have hI : Fintype.card I ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin (n + 1)))
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _ : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankOneThirdLayer_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankOneThirdLayer_chart_cover

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_of_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerSixteenRankOne_le_of_profile_bound
