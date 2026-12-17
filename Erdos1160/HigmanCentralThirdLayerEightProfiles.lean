module

public import Erdos1160.Classes
public import Erdos1160.ElementaryThirdLayerRelations

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- The third layer is central elementary abelian of order eight and
the second layer is noncentral. -/
def HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 8 ∧ ∀ x ∈ K, x ^ 2 = 1

/-- The coordinate space for an elementary third layer of order eight. -/
abbrev EightCoordinateSpace := Fin 3 → ZMod 2

/-- Binary coordinates on the third layer. -/
abbrev EightCentralCoordinates (G : Type*) [Group G] :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative EightCoordinateSpace

/-- A vector-valued pairing of the two elementary upper quotients. -/
abbrev EightLayerPairing (G : Type*) [Group G] :=
  ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) →ₗ[ZMod 2]
    ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] EightCoordinateSpace

/-- The pairing gives the actual commutator on the chosen third-layer coordinates. -/
def RepresentsEightLayerPairing {G : Type*} [Group G]
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let qV (x : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  ∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆

/-- The first scalar action has rank at least four in some third-layer coordinates. -/
def HasCentralThirdLayerEightHighScalar (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G),
      RepresentsEightLayerPairing e c ∧
        4 ≤ Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range

/-- The chosen scalar action has rank two or three, and every scalar
projection has rank at most three. -/
def HasCentralThirdLayerEightMediumScalar (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G),
      RepresentsEightLayerPairing e c ∧
        2 ≤ Module.finrank (ZMod 2) (c.compr₂ (LinearMap.proj 0)).flip.range ∧
        ∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 3

/-- The action is nonzero and every scalar projection has rank at most one. -/
def HasCentralThirdLayerEightRankAtMostOne (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : EightCentralCoordinates G) (c : EightLayerPairing G),
      RepresentsEightLayerPairing e c ∧ c ≠ 0 ∧
        ∀ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 1

/-- Three binary coordinates give a third layer of order eight. -/
theorem thirdLayer_card_of_three_coordinates {G : Type*} [Group G] (e : EightCentralCoordinates G) :
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ 3 := by
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin 3 → ZMod 2) = 2 ^ 3
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private theorem binaryCoordinates_of_card_eight {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 8)
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1) :
    Nonempty (EightCentralCoordinates G) := by
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  have hs (a : K) : a ^ 2 = 1 := Subtype.ext (hsq a a.property)
  obtain ⟨d, ⟨e⟩⟩ := finite_mulEquiv_binary_of_sq_eq_one hs
  have h : 2 ^ d = 8 := by
    rw [← Nat.card_fin d, ← Nat.card_zmod (n := 2), ← Nat.card_fun]
    exact (Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)).symm.trans hcard
  have hd : d = 3 := Nat.pow_right_injective (by decide : 1 < 2) h
  subst d
  exact ⟨e⟩

private theorem exists_eight_first_coordinate (l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    ∃ u : EightCoordinateSpace ≃ₗ[ZMod 2] EightCoordinateSpace, ∀ x, u x 0 = l x := by
  let A : EightCoordinateSpace →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => l)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := exists_binary_evaluation_one l hl
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change l (f 0 • v) = f i
    simp [hv, hi]
  have hd : Module.finrank (ZMod 2) EightCoordinateSpace = 3 := by simp [EightCoordinateSpace]
  obtain ⟨hr, u, hu⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  exact ⟨u, fun x => (hu x 0).symm⟩

private theorem exists_eight_first_coordinate_realization {G : Type*} [Group G]
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c)
    (l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    ∃ (e' : EightCentralCoordinates G) (c' : EightLayerPairing G),
      RepresentsEightLayerPairing e' c' ∧ c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
  obtain ⟨u, hu⟩ := exists_eight_first_coordinate l hl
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
    exact hu (c a b)

private theorem eight_scalarRank_zero {G : Type*} [Group G] (c : EightLayerPairing G) :
    Module.finrank (ZMod 2) (c.compr₂ (0 : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2)).flip.range = 0 := by
  have h : (c.compr₂ (0 : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2)).flip = 0 := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    rfl
  rw [h, LinearMap.range_zero, finrank_bot]

private theorem eight_scalarRank_le_three_of_not_high {G : FiniteGrp.{0}}
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (hHigh : ¬ HasCentralThirdLayerEightHighScalar G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c)
    (l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2) :
    Module.finrank (ZMod 2) (c.compr₂ l).flip.range ≤ 3 := by
  by_cases hl : l = 0
  · rw [hl, eight_scalarRank_zero]
    decide
  · by_contra! hr
    obtain ⟨e', c', hc', hmatch⟩ := exists_eight_first_coordinate_realization e c hc l hl
    apply hHigh
    refine ⟨hcent, e', c', hc', ?_⟩
    rw [hmatch]
    exact hr

/-- Every central elementary order-eight third layer with noncentral
second layer belongs to one of the three scalar action rank families. -/
theorem centralElementaryThirdLayerOrderEight_cover {G : FiniteGrp.{0}}
    (h : HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight G) :
    HasCentralThirdLayerEightHighScalar G ∨ HasCentralThirdLayerEightMediumScalar G ∨
      HasCentralThirdLayerEightRankAtMostOne G := by
  by_cases hHigh : HasCentralThirdLayerEightHighScalar G
  · exact Or.inl hHigh
  obtain ⟨hncent, hcent, hcard, hsq⟩ := h
  obtain ⟨e⟩ := binaryCoordinates_of_card_eight hcard hsq
  obtain ⟨c, hc⟩ := exists_elementaryThirdLayer_commutator_pairing hcent e
  by_cases hm : ∃ l : EightCoordinateSpace →ₗ[ZMod 2] ZMod 2, 2 ≤ Module.finrank (ZMod 2) (c.compr₂ l).flip.range
  · obtain ⟨l, hl⟩ := hm
    have hl₀ : l ≠ 0 := by
      intro hzero
      rw [hzero, eight_scalarRank_zero] at hl
      omega
    obtain ⟨e', c', hc', hmatch⟩ := exists_eight_first_coordinate_realization e c hc l hl₀
    refine Or.inr (Or.inl ⟨hcent, e', c', hc', ?_, eight_scalarRank_le_three_of_not_high hcent hHigh e' c' hc'⟩)
    rwa [hmatch]
  · apply Or.inr
    apply Or.inr
    refine ⟨hcent, e, c, hc, ?_, ?_⟩
    · intro hz
      apply hncent
      intro y hy
      rw [mem_center_iff]
      intro x
      have hcomm : ⁅y, x⁆ = 1 := by simpa [hz] using (hc ⟨y, hy⟩ x).symm
      exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
    · intro l
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hl => hm ⟨l, hl⟩)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralElementaryThirdLayerOrderEight_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralElementaryThirdLayerOrderEight_cover
