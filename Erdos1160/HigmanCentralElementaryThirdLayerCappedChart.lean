module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarChart
public import Erdos1160.HigmanBinaryRankBoundedArrays

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# Scalar rank caps for a central elementary third layer
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- One scalar projection of the mixed pairing has rank `r`, and all scalar
projections have rank at most `r`. -/
def HasCentralElementaryThirdLayerMaximumScalarRank (t r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : CentralElementaryThirdLayerCoordinates t G) (c : CentralElementaryThirdLayerPairing t G)
      (l : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      RepresentsCentralElementaryThirdLayerPairing e c ∧
      Module.finrank (ZMod 2) (c.compr₂ l).flip.range = r ∧
      ∀ a : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        Module.finrank (ZMod 2) (c.compr₂ a).flip.range ≤ r

private theorem maximumScalar_first_coordinate {G : FiniteGrp.{0}} {t r : ℕ}
    (h : HasCentralElementaryThirdLayerMaximumScalarRank t r G) :
    exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
      ∃ (e : CentralElementaryThirdLayerCoordinates t G) (c : CentralElementaryThirdLayerPairing t G),
        RepresentsCentralElementaryThirdLayerPairing e c ∧
        Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range = r ∧
        ∀ a : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
          Module.finrank (ZMod 2) (c.compr₂ a).flip.range ≤ r := by
  obtain ⟨hcent, e, c, l, hc, hr, hcap⟩ := h
  by_cases hr₀ : r = 0
  · rw [hr₀] at hcap ⊢
    exact ⟨hcent, e, c, hc, Nat.eq_zero_of_le_zero (hcap (LinearMap.proj 0)), hcap⟩
  let U := Fin (t + 1) → ZMod 2
  have hl : l ≠ 0 := by
    rintro rfl
    have hz : (c.compr₂ (0 : U →ₗ[ZMod 2] ZMod 2)).flip = 0 := by
      ext x y
      rfl
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    exact hr₀ hr.symm
  let A : U →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => l)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨x, hx⟩ := exists_binary_evaluation_one l hl
    refine ⟨f 0 • x, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    change l (f 0 • x) = f j
    simp [hj, hx]
  have hd : Module.finrank (ZMod 2) U = t + 1 := by simp [U]
  obtain ⟨_, u, hu⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨hcent, e', c', ?_, ?_, ?_⟩
  · intro y x
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (g : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let w (a : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (w y) (v x)))))) : G) = ⁅(y : G), x⁆
    rw [LinearEquiv.symm_apply_apply]
    exact hc y x
  · have he : c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (hu (c x y) 0).symm
    rwa [he]
  · intro a
    have he : c'.compr₂ a = c.compr₂ (a.comp u.toLinearMap) := rfl
    rw [he]
    exact hcap _

/-- The normalized first action and the rank caps on the other actions. -/
def CappedFirstScalarRelators {d k r t : ℕ} (hk : r ≤ k)
    (c : CentralThirdLayerRelatorData d k (t + 1)) : Prop :=
  DiagonalFirstScalarRelators hk c ∧
    ∀ s : Fin t, HasBinaryArrayRankAtMost r (fun i j => c.action i j s.succ)

/-- Groups admitting normalized relators with rank-capped actions. -/
def HasCappedFirstScalarChart {k r : ℕ} (d t : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k (t + 1),
    CappedFirstScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

/-- An actual group at a specified maximum scalar rank has a rank-capped chart. -/
theorem centralElementaryThirdLayer_cappedChart_cover {G : FiniteGrp.{0}} {n t r : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralElementaryThirdLayerMaximumScalarRank t r G) :
    ∃ d k : ℕ, d + k + (t + 1) = n ∧ d = Group.rank G ∧ r ≤ d ∧
      ∃ hk : r ≤ k, HasCappedFirstScalarChart d t hk G := by
  obtain ⟨hcent, e, c, hc, hrank, hcap⟩ := maximumScalar_first_coordinate h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let d := Group.rank G
  let k := n - d - (t + 1)
  have hK : Nat.card K = 2 ^ (t + 1) := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin (t + 1) → ZMod 2) = 2 ^ (t + 1)
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdn : d + (t + 1) ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : ((t + 1) + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ (((t + 1) + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨s, hrd, hrk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs' : s = r := hs.trans hrank
  clear hs
  subst s
  let v := bV.equivFun
  have hdiag (i : Fin d) (a : W) :
      c a (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w a) := by
    have hi : v.symm (Pi.single i 1) = bV i := by
      apply v.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, v, Module.Basis.equivFun_self, eq_comm]
    rw [hi]
    exact hb i a
  obtain ⟨C, hA, hC, hJac, hChart⟩ :=
    exists_centralThirdLayer_diagonalChart_with_action_of_coordinates 0 hrk v w hcent e c hc hdiag
  have hLow (s : Fin t) : HasBinaryArrayRankAtMost r (fun i j => C.action i j s.succ) := by
    have he : (fun i j => C.action i j s.succ) =
        fun i j => (c.compr₂ (LinearMap.proj s.succ)).flip
          (v.symm (Pi.single i 1)) (w.symm (Pi.single j 1)) :=
      funext fun i => funext fun j => congrFun (hA i j) s.succ
    rw [he]
    exact hasBinaryArrayRankAtMost_of_pairing r _ (hcap (LinearMap.proj s.succ)) _ _
  exact ⟨d, k, by omega, rfl, hrd, hrk, C, ⟨⟨hC, hJac⟩, hLow⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralElementaryThirdLayer_cappedChart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralElementaryThirdLayer_cappedChart_cover
