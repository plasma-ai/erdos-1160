module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarChart
public import Erdos1160.HigmanCommonInputThirdLayerCount

import all Erdos1160.TwoGroupSmallThirdLayer
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.ThirdLayerCommonInputPencil

/-!
# Counting central elementary third layers with scalar rank one
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The mixed pairing is nonzero and all its scalar projections have rank at most one. -/
def HasCentralElementaryThirdLayerRankOne (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : CentralElementaryThirdLayerCoordinates s G) (c : CentralElementaryThirdLayerPairing s G),
      RepresentsCentralElementaryThirdLayerPairing e c ∧ c ≠ 0 ∧
        ∀ ℓ : (Fin (s + 1) → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).flip.range ≤ 1

/-- Every rank-one profile admits a chart whose first `s + 1` lower
coordinates vanish on each strict pair. -/
theorem centralElementaryRankOneThirdLayer_chart_cover {G : FiniteGrp.{0}} {n s : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralElementaryThirdLayerRankOne s G) :
    ∃ d k : ℕ, d + k + (s + 1) = n ∧ d = Group.rank G ∧ 1 ≤ d ∧
      ∃ hk : s + 1 ≤ k, HasCommonInputThirdLayerChart d (s + 1) hk G := by
  obtain ⟨hcent, e, c, hc, hcne, hrank⟩ := h
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  let φ : Multiplicative (Fin (s + 1) → 𝔽₂) →* G := K.subtype.comp e.symm.toMonoidHom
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
  have hK : Nat.card K = 2 ^ (s + 1) := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin (s + 1) → 𝔽₂) = 2 ^ (s + 1)
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  let d := Group.rank G
  let k := n - d - (s + 1)
  have hdn : d + (s + 1) ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : ((s + 1) + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ (((s + 1) + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨hd₁, hk', hchart⟩ := exists_commonInputThirdLayerChart_of_pairing hd hk hcent e c a b hc ha hfac
  exact ⟨d, k, by omega, rfl, hd₁, hk', hchart⟩

/-- The exponent of the chart bound at fixed upper and lower dimensions. -/
def centralElementaryThirdLayerRankOneExponent (t d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - t * (d - 1).choose 2 + t * D + t * k + t * t

/-- At each order and third-layer dimension, one upper rank indexes the chart count. -/
theorem gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound {s : ℕ}
    (n E : ℕ) (P : ℕ → Prop)
    (hE : ∀ d k : ℕ, d + k + (s + 1) = n → 1 ≤ d → s + 1 ≤ k → P d →
      centralElementaryThirdLayerRankOneExponent (s + 1) d k ≤ E) :
    gWith (fun G => HasCentralElementaryThirdLayerRankOne s G ∧ P (Group.rank G)) (2 ^ n) ≤
      (n + 1) * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) // 1 ≤ i.val ∧ i.val + (s + 1) + (s + 1) ≤ n ∧ P i.val}
  let Q (i : I) := HasCommonInputThirdLayerChart (k := n - i.val.val - (s + 1)) i.val.val (s + 1)
    (by have := i.property.2.1; omega)
  have hcover : gWith (fun G => HasCentralElementaryThirdLayerRankOne s G ∧ P (Group.rank G))
      (2 ^ n) ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
    apply gWith_le_sum_of_order_cover Q
    intro G hG h
    obtain ⟨d, k, hdk, hr, hd, hk, hchart⟩ := centralElementaryRankOneThirdLayer_chart_cover hG h.1
    let i : I := ⟨⟨d, by omega⟩, hd, (by change d + (s + 1) + (s + 1) ≤ n; omega), hr.symm ▸ h.2⟩
    have he : n - d - (s + 1) = k := by omega
    exact ⟨i, by simpa only [Q, i, he] using hchart⟩
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - (s + 1)
    have hd : 1 ≤ d := i.property.1
    have hk : s + 1 ≤ k := by
      have := i.property.2.1
      dsimp [k, d]
      omega
    have hdk : d + k + (s + 1) = n := by
      have := i.property.2.1
      dsimp [k, d]
      omega
    have horder : ((s + 1) + k) + d = n := by omega
    have hchart := gWith_commonInputThirdLayerChart_le hd hk
    rw [horder] at hchart
    exact hchart.trans (Nat.pow_le_pow_right (by decide) (hE d k hdk hd hk i.property.2.2))
  have hI : Fintype.card I ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin (n + 1)))
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _ : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralElementaryRankOneThirdLayer_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralElementaryRankOneThirdLayer_chart_cover

/-- info: 'Erdos1160.Higman.gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralElementaryThirdLayerRankOne_le_of_profile_bound
