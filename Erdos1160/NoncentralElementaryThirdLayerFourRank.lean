module

public import Erdos1160.NoncentralElementaryThirdLayerFourForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Transposing a scalar pairing preserves the dimension of its range. -/
theorem finrank_range_flip_of_finite {F W V : Type*} [Field F]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (c : W →ₗ[F] V →ₗ[F] F) :
    Module.finrank F c.flip.range = Module.finrank F c.range := by
  have hflip : c.flip = c.dualMap.comp (Module.evalEquiv F V).toLinearMap := by
    ext v w
    rfl
  rw [hflip, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The projected mixed pairing and the lower commutator form have the same
rank for a noncentral elementary third layer of order four. -/
theorem rank_mixed_pairing_eq_rank_secondLayer_form_of_noncentral_elementary_four [Finite G]
    (hG : IsPGroup 2 G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let W := ExponentTwoLayerSpace R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let qW : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
    let qV : G →* Multiplicative V :=
      (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    Nat.card K = 4 → ¬ K ≤ center G → (∀ z ∈ K, z ^ 2 = 1) →
    ∀ (e : L.subgroupOf R ≃* Multiplicative (ZMod 2)) (B : LinearMap.BilinForm (ZMod 2) W)
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      (∀ r s : R, B (qW r).toAdd (qW s).toAdd = (e ⟨⁅r, s⁆, hmem r s⟩).toAdd) →
    ∀ c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2,
      (∀ (r : R) (g : G), c (qW r).toAdd (qV g).toAdd = 0 ↔ ⁅g, (r : G)⁆ ∈ L) →
      Module.finrank (ZMod 2) c.flip.range = Module.finrank (ZMod 2) B.range := by
  dsimp only
  intro hK hnc h₂ e B hmem hB c hc
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let W := ExponentTwoLayerSpace R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let qW : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  let qV : G →* Multiplicative V :=
    (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hqV : Function.Surjective qV :=
    (QuotientGroup.mk'_surjective _).comp (Subgroup.topEquiv (G := G)).symm.surjective
  let _ : Finite W := finite_exponentTwoLayerSpace R
  let _ : Finite V := finite_exponentTwoLayerSpace ⊤
  let _ : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  let _ : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hL := exponentTwoLayer_card_two_of_noncentral_card_four hG K hK hnc
  have hcL := normal_card_two_le_center L hL
  have hCK (r : R) (z : G) (hz : z ∈ K) : Commute (r : G) z :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z, hz⟩
  obtain ⟨x, hx⟩ : ∃ x : G, ¬ ∀ z ∈ K, Commute x z := by
    by_contra! h
    exact hnc fun z hz => mem_center_iff.mpr fun x => (h x z hz).eq
  have hker : c.ker = B.ker := by
    ext w
    obtain ⟨r, hr⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) (Multiplicative.ofAdd w)
    have hw : (qW r).toAdd = w := congrArg Multiplicative.toAdd hr
    rw [← hw, secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB,
      ← mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary hcL r hCK h₂ x hx
        (mem_exponentTwoLayer_of_commute_of_noncentralCardFour K hK hL hnc)]
    constructor
    · intro hr g
      exact (hc r g).mp (congrArg (fun f : V →ₗ[ZMod 2] ZMod 2 => f (qV g).toAdd) hr)
    · intro hr
      change c (qW r).toAdd = 0
      apply LinearMap.ext
      intro v
      obtain ⟨g, hg⟩ := hqV (Multiplicative.ofAdd v)
      have hv : (qV g).toAdd = v := congrArg Multiplicative.toAdd hg
      rw [← hv]
      exact (hc r g).mpr (hr g)
  rw [finrank_range_flip_of_finite]
  have hc' := c.finrank_range_add_finrank_ker
  have hB' := B.finrank_range_add_finrank_ker
  rw [hker] at hc'
  exact Nat.add_right_cancel (hc'.trans hB'.symm)

end Erdos1160

/-- info: 'Erdos1160.finrank_range_flip_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finrank_range_flip_of_finite

/-- info: 'Erdos1160.rank_mixed_pairing_eq_rank_secondLayer_form_of_noncentral_elementary_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_mixed_pairing_eq_rank_secondLayer_form_of_noncentral_elementary_four
