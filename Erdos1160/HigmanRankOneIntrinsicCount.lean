module

public import Erdos1160.HigmanRankOneGroupChart
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.ThirdLayerLargePairingCount
public import Erdos1160.ThirdLayerScalarRelations
public import Erdos1160.HigmanJacobiDiagonal

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- The third-layer commutator pairing has rank one in the ambient quotient variable. -/
def HasRankOneThirdLayerPairing (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV (x : G) : V := Additive.ofMul
    (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  ∃ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
    (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) ∧
    Module.finrank (ZMod 2) c.flip.range = 1

/-- The two nonzero rank regimes cover noncentral second layers when the third layer has order two. -/
theorem thirdLayerPairing_large_or_rankOne {G : FiniteGrp.{0}}
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2)
    (hNC : ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ center G) :
    HasLargeThirdLayerPairing G ∨ HasRankOneThirdLayerPairing G := by
  obtain ⟨e, c, _, hc, _, hnonzero, _⟩ := exists_thirdLayer_scalar_relations hP3
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  have hpos : 0 < Module.finrank (ZMod 2) c.flip.range := by
    by_contra! hzero
    have hf : c.flip.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
    apply hNC (hnonzero.mp ?_)
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    have hv : c.flip v ∈ c.flip.range := ⟨v, rfl⟩
    rw [hf, Submodule.mem_bot] at hv
    exact congrArg (fun f : W →ₗ[ZMod 2] ZMod 2 => f w) hv
  by_cases h : 2 ≤ Module.finrank (ZMod 2) c.flip.range
  · exact Or.inl ⟨e, c, hc, h⟩
  · exact Or.inr ⟨e, c, hc, by omega⟩

/-- A group of this rank has a rank-one chart with some alternating form parameter. -/
theorem exists_rankOneThirdLayerChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d + 1)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hP : HasRankOneThirdLayerPairing G) :
    ∃ (hk' : 1 ≤ k) (t : ℕ), 2 * t ≤ d ∧ ∃ C : ThirdLayerRelatorData (d + 1) k,
      RankOneThirdLayerRelators hk' t C ∧ Nonempty (ThirdLayerChart C G) := by
  obtain ⟨e, c, hc, hRank⟩ := hP
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, _, hrk, hrank, bV, eW, h⟩ := exists_diagonalCommutatorPairing_bases c.flip hd hk
  have hr : r = 1 := hrank.trans hRank
  clear hrank hRank
  subst r
  refine ⟨hrk, exists_rankOneThirdLayerChart_of_coordinates hrk bV.equivFun eW e c hc ?_⟩
  intro i a
  have he : bV.equivFun.symm (Pi.single i 1) = bV i := by
    apply bV.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
  rw [he]
  exact h i a

/-- The rank-one pairing count for fixed elementary quotient dimensions. -/
theorem gWith_rankOneThirdLayerPairing_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    gWith (fun G => Group.rank G = d + 1 ∧ HasRankOneThirdLayerPairing G) (2 ^ ((k + 1) + (d + 1))) ≤
      (d + 1) * 2 ^ k * 2 ^ ((k + 1) * (d + 1) * (d + 2) / 2 - 2 * d.choose 2) := by
  apply gWith_rankOneThirdLayerCharts_le_of_cover d hk
  intro G hcard hP
  obtain ⟨hRank, e, c, hc, hr⟩ := hP
  have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  obtain ⟨hd, hk'⟩ := thirdLayer_dimensions_of_rank_order hcard hRank hP3
  obtain ⟨_, t, ht, C, hC, hchart⟩ := exists_rankOneThirdLayerChart_of_pairing hd hk' ⟨e, c, hc, hr⟩
  exact ⟨t, ht, C, hC, hchart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le
