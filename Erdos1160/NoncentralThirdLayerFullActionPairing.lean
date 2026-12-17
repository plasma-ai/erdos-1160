module

public import Erdos1160.NoncentralThirdLayerFullAction
public import Erdos1160.NoncentralThirdLayerRestrictedPairing
public import Erdos1160.ExponentTwoLayerBranching

import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The fixed-subgroup condition makes the binary conjugation action onto the
full dual of the two-dimensional third-layer quotient. -/
theorem exists_noncentral_thirdLayer_order_eight_full_action {G : Type*} [Group G] [Finite G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let T := ExponentTwoLayerSpace K
    let qV (g : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let qT (z : K) : T := Additive.ofMul (QuotientGroup.mk' (L.subgroupOf K) z)
    Nat.card K = 8 → Nat.card L = 2 → K ⊓ center G ≤ L →
      Module.finrank (ZMod 2) T = 2 ∧
      ∃ (e : L ≃* Multiplicative (ZMod 2)) (A : T →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
        Function.Surjective A.flip ∧
        (∀ (z : K) (g : G), ((e.symm (Multiplicative.ofAdd (A (qT z) (qV g)))) : G) = ⁅(z : G), g⁆) ∧
        ∀ g : G, (qV g) ∈ A.flip.ker ↔ ∀ z : K, Commute (z : G) g := by
  dsimp only
  intro hK hL hfix
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let T := ExponentTwoLayerSpace K
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let π : K →* Multiplicative T := QuotientGroup.mk' (L.subgroupOf K)
  let ρ : (⊤ : Subgroup G) →* Multiplicative V := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  have hLcent : L ≤ center G := normal_card_two_le_center L hL
  have hcomm : ⁅K, ⊤⁆ ≤ L := le_sup_left
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : L ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq hL (Nat.card_zmod 2)
  have hπker (z : K) (hz : z ∈ π.ker) (g : (⊤ : Subgroup G)) : Commute (z : G) (g : G) := by
    rw [show π.ker = L.subgroupOf K from QuotientGroup.ker_mk' _] at hz
    exact (mem_center_iff.mp (hLcent hz) (g : G)).symm
  have hρker (g : (⊤ : Subgroup G)) (hg : g ∈ ρ.ker) (z : K) : Commute (z : G) (g : G) := by
    rw [show ρ.ker = R.subgroupOf (⊤ : Subgroup G) from QuotientGroup.ker_mk' _] at hg
    exact (secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL ⟨g, hg⟩ z).symm
  obtain ⟨A, hA⟩ := exists_scalarMixedPairing_of_central_values (W := T) (V := V)
    hLcent hcomm π (QuotientGroup.mk'_surjective _) ρ (QuotientGroup.mk'_surjective _) hπker hρker e
  have hR (z : K) (g : G) :
      ((e.symm (Multiplicative.ofAdd (A (π z).toAdd (ρ ⟨g, mem_top g⟩).toAdd))) : G) = ⁅(z : G), g⁆ :=
    hA z ⟨g, mem_top g⟩
  have hzero (z : K) (g : G) : A (π z).toAdd (ρ ⟨g, mem_top g⟩).toAdd = 0 ↔ Commute (z : G) g := by
    have h1 : ((e.symm (Multiplicative.ofAdd 0)) : G) = 1 := congrArg Subtype.val e.symm.map_one
    constructor
    · intro h
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← hR, h, h1]
    · intro h
      apply Multiplicative.ofAdd.injective
      apply e.symm.injective
      apply Subtype.ext
      rw [hR, h1, h.commutator_eq]
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (L.subgroupOf K) t.toMul
    have hzT : (π z).toAdd = t := congrArg Additive.ofMul hz
    have hzC : (z : G) ∈ center G := by
      apply mem_center_iff.mpr
      intro g
      exact ((hzero z g).mp (by rw [hzT, ht, LinearMap.zero_apply])).symm.eq
    have hzL := hfix ⟨z.property, hzC⟩
    have hz1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hzL
    rw [hz1] at hzT
    exact hzT.symm
  have hcard := L.relIndex_mul_card K
  rw [inf_eq_left.mpr (exponentTwoLayer_le K), hK, hL] at hcard
  have hidx : L.relIndex K = 4 := by omega
  have hdim : Module.finrank (ZMod 2) T = 2 :=
    Nat.pow_right_injective (by decide : 1 < 2) ((exponentTwoLayer_relIndex K).symm.trans hidx)
  let _ : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let _ : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  refine ⟨hdim, e, A, LinearMap.flip_surjective_iff₂.mpr hi, hR, fun g => ?_⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h z
    exact (hzero z g).mp (congrArg (fun f : T →ₗ[ZMod 2] ZMod 2 => f (π z).toAdd) h)
  · intro h
    apply LinearMap.ext
    intro t
    obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (L.subgroupOf K) t.toMul
    have hzT : (π z).toAdd = t := congrArg Additive.ofMul hz
    rw [← hzT]
    exact (hzero z g).mpr (h z)

end Erdos1160

/-- info: 'Erdos1160.exists_noncentral_thirdLayer_order_eight_full_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_noncentral_thirdLayer_order_eight_full_action
