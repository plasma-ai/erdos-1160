module

public import Erdos1160.ExponentTwoLayerChildren
public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

import all Erdos1160.HigmanCentralThirdLayerEightRankOneChart
import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.ElementaryThirdLayerCommonInputSquare
import Erdos1160.HigmanCentralThirdLayerDiagonalChart
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Central third-layer charts for common-input mixed actions
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- For a central third layer with t coordinates, the first t lower
coefficients vanish on strict hyperplane pairs. Mixed actions are supported in
those lower coordinates and the first upper coordinate. -/
def CommonInputThirdLayerRelators {d k t : ℕ} (hk : t ≤ k)
    (c : CentralThirdLayerRelatorData d k t) : Prop :=
  (∀ (p : RankOneHPair d) (s : Fin t), (c.coeff p.val).1 (Fin.castLE hk s) = 0) ∧
    ∀ (i : Fin d) (j : Fin k) (s : Fin t), 0 < i.val ∨ t ≤ j.val → c.action i j s = 0

/-- The chart records all upper squares and all remaining commutator coefficients. -/
def HasCommonInputThirdLayerChart {k : ℕ} (d t : ℕ) (hk : t ≤ k) (G : FiniteGrp.{0}) :
    Prop :=
  ∃ c : CentralThirdLayerRelatorData d k t,
    CommonInputThirdLayerRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

/-- A mixed action with one common upper functional admits a chart adapted to
the mixed action and the square quotient. -/
theorem exists_commonInputThirdLayerChart_of_pairing {G : FiniteGrp.{0}} {d k t : ℕ}
    (hd : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    let Y := Fin t → 𝔽₂
    ∀ (e : K ≃* Multiplicative Y) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] Y)
      (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] Y),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (w y) (v x)))) : G) = ⁅(y : G), x⁆) →
      a ≠ 0 → (∀ u x, c u x = a x • b u) →
      1 ≤ d ∧ ∃ hk' : t ≤ k, HasCommonInputThirdLayerChart d t hk' G := by
  dsimp only
  intro e c a b hc ha hfac
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let Y := Fin t → 𝔽₂
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  let : FiniteDimensional 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨s, hs⟩ := exists_elementaryThirdLayer_square_map hcent e
  obtain ⟨hjoint, hτcomm, _⟩ :=
    elementaryThirdLayer_commonInput_squareQuotient hcent e c s a b hc hs ha hfac
  let B := b.range
  let τ := B.mkQ.comp s
  let joint := b.rangeRestrict.prod τ
  obtain ⟨E⟩ := quotient_prod_linearEquiv B
  let L : (B × (Y ⧸ B)) ≃ₗ[𝔽₂] Y := (LinearEquiv.prodComm 𝔽₂ B (Y ⧸ B)).trans E
  let F := L.toLinearMap.comp joint
  have hF : Function.Surjective F := L.surjective.comp hjoint
  obtain ⟨hd₁, v, hv⟩ := exists_binary_first_functional_coordinates hd a ha
  obtain ⟨hk', w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk F hF
  obtain ⟨C, hAct, hLifts, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates v w hcent e c hc
  let i₀ : Fin d := ⟨0, hd₁⟩
  have hzero (i : Fin d) (hi : i₀ ≠ i) : a (v.symm (Pi.single i 1)) = 0 := by
    rw [hv, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hi]
  refine ⟨hd₁, hk', C, ⟨?_, ?_⟩, hChart⟩
  · intro p o
    let j := p.val.val.1
    let m := p.val.val.2
    have hij : i₀ < j := p.property.2
    have hjm : j < m := p.property.1
    have him := hij.trans hjm
    let u := w.symm (C.coeff p.val).1
    have hb : b u = 0 := by
      have h₁ : a (v.symm (Pi.single i₀ 1)) = 1 := by
        rw [hv, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
      have h := hJac ⟨(i₀, j, m), hij, hjm⟩
      change c u (v.symm (Pi.single i₀ 1)) +
        c (w.symm (C.coeff ⟨(i₀, m), him.le⟩).1) (v.symm (Pi.single j 1)) +
        c (w.symm (C.coeff ⟨(i₀, j), hij.le⟩).1) (v.symm (Pi.single m 1)) = 0 at h
      simpa only [hfac, h₁, hzero j hij.ne, hzero m him.ne, one_smul, zero_smul, add_zero] using h
    obtain ⟨x, y, hlift⟩ := hLifts p.val p.property.1
    have hτ : τ u = 0 := by
      dsimp only [u]
      rw [hlift, LinearEquiv.symm_apply_apply]
      exact hτcomm x y
    have hFu : F u = 0 := by
      change L (joint u) = 0
      rw [show joint u = 0 from Prod.ext (Subtype.ext hb) hτ, map_zero]
    have he := hw u o
    rw [hFu, Pi.zero_apply] at he
    simpa only [u, LinearEquiv.apply_symm_apply] using he.symm
  · intro i j o h
    rw [hAct i j, hfac]
    rcases h with hi | hj
    · have hne : i₀ ≠ i := fun he => hi.ne (congrArg Fin.val he)
      simp only [hzero i hne, zero_smul, Pi.zero_apply]
    · let u := w.symm (Pi.single j 1)
      have hFu : F u = 0 := by
        funext l
        rw [hw, show w u = Pi.single j 1 from w.apply_symm_apply _, Pi.zero_apply]
        apply Pi.single_eq_of_ne
        intro he
        have h' : l.val = j.val := congrArg Fin.val he
        exact (l.isLt.trans_le hj).ne h'
      have hJ : joint u = 0 := L.injective (by
        change F u = L 0
        rw [map_zero, hFu])
      have hb : b u = 0 := congrArg (fun p : B × (Y ⧸ B) => (p.1 : Y)) hJ
      change (a (v.symm (Pi.single i 1)) • b u) o = 0
      simp only [hb, smul_zero, Pi.zero_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_commonInputThirdLayerChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_commonInputThirdLayerChart_of_pairing
