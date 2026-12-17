module

public import Erdos1160.NoncentralElementaryThirdLayerFourForm
public import Erdos1160.NoncentralThirdLayerRestrictedPairing
public import Erdos1160.SubmodulePreimageHom

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- A binary character descends to the first exponent-two quotient. -/
theorem exists_binary_character_linear_form (a : G →* Multiplicative (ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let q : G →* Multiplicative V :=
      (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    ∃ α : V →ₗ[ZMod 2] ZMod 2, ∀ g : G, α (q g).toAdd = (a g).toAdd := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  have hker := exponentTwoLayer_top_le_ker a (fun x y => Commute.all (a x) (a y))
    (fun x => (congrArg (fun n : ℕ => a x ^ n) (Nat.card_zmod 2).symm).trans pow_card_eq_one')
  let a' : Multiplicative V →* Multiplicative (ZMod 2) :=
    QuotientGroup.lift (R.subgroupOf ⊤) (a.comp (⊤ : Subgroup G).subtype) (fun _ hx => hker hx)
  let α : V →ₗ[ZMod 2] ZMod 2 := (show V →+ ZMod 2 from a'.toAdditive).toZModLinearMap 2
  exact ⟨α, fun g => rfl⟩

/-- On the radical of the lower commutator form and the kernel of the
conjugation character, the remaining mixed commutator is a scalar pairing. -/
theorem exists_radical_pairing_of_noncentral_elementary_four [Finite G] (hG : IsPGroup 2 G) :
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
    ∀ (α : V →ₗ[ZMod 2] ZMod 2),
      (∀ g : G, α (qV g).toAdd = 0 ↔ ∀ z ∈ K, Commute g z) →
    ∀ eL : L ≃* Multiplicative (ZMod 2),
      ∃ b : LinearMap.ker B →ₗ[ZMod 2] LinearMap.ker α →ₗ[ZMod 2] ZMod 2,
        ∀ (r : R) (g : G) (hr : (qW r).toAdd ∈ LinearMap.ker B) (hg : (qV g).toAdd ∈ LinearMap.ker α),
          ((eL.symm (Multiplicative.ofAdd (b ⟨(qW r).toAdd, hr⟩ ⟨(qV g).toAdd, hg⟩))) : G) = ⁅(r : G), g⁆ := by
  dsimp only
  intro hK hnc h₂ e B hmem hB α hα eL
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let W := ExponentTwoLayerSpace R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let qW : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  let qV : G →* Multiplicative V :=
    (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  let E := ((LinearMap.ker B).toAddSubgroup.toSubgroup.comap qW).map R.subtype
  let H := (LinearMap.ker α).toAddSubgroup.toSubgroup.comap qV
  let π := submodulePreimageMapHom R qW (LinearMap.ker B)
  let ρ := submodulePreimageHom qV (LinearMap.ker α)
  have hπ := submodulePreimageMapHom_surjective R qW (QuotientGroup.mk'_surjective _) (LinearMap.ker B)
  have hqV : Function.Surjective qV :=
    (QuotientGroup.mk'_surjective _).comp (Subgroup.topEquiv (G := G)).symm.surjective
  have hρ := submodulePreimageHom_surjective qV hqV (LinearMap.ker α)
  have hL := exponentTwoLayer_card_two_of_noncentral_card_four hG K hK hnc
  have hcL := normal_card_two_le_center L hL
  have hCK (r : R) (z : G) (hz : z ∈ K) : Commute (r : G) z :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z, hz⟩
  obtain ⟨x, hx⟩ : ∃ x : G, ¬ ∀ z ∈ K, Commute x z := by
    by_contra! h
    exact hnc fun z hz => mem_center_iff.mpr fun x => (h x z hz).eq
  have hHr (g : G) (hg : g ∈ H) : ∀ z ∈ K, Commute g z := (hα g).mp hg
  have hEr (r : G) (hr : r ∈ E) (s : R) : Commute r (s : G) := by
    obtain ⟨y, hy, rfl⟩ := hr
    exact (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB y).mp hy s
  have hE : ⁅E, ⊤⁆ ≤ L := by
    apply commutator_le.mpr
    intro r hr g _
    let rR : R := ⟨r, Subgroup.map_subtype_le _ hr⟩
    have h := mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary hcL rR hCK h₂ x hx
      (mem_exponentTwoLayer_of_commute_of_noncentralCardFour K hK hL hnc)
    rw [← commutatorElement_inv]
    exact L.inv_mem (h.mpr (hEr r hr) g)
  have hπker (r : E) (hr : r ∈ π.ker) (g : H) : Commute (r : G) (g : G) := by
    rw [show π.ker = _ from submodulePreimageMapHom_ker R qW (LinearMap.ker B)] at hr
    change (r : G) ∈ qW.ker.map R.subtype at hr
    obtain ⟨y, hy, he⟩ := hr
    change y ∈ (QuotientGroup.mk' (K.subgroupOf R)).ker at hy
    rw [QuotientGroup.ker_mk'] at hy
    have he' : (y : G) = (r : G) := he
    rw [← he']
    exact (hHr g g.property y hy).symm
  have hρker (g : H) (hg : g ∈ ρ.ker) (r : E) : Commute (r : G) (g : G) := by
    rw [show ρ.ker = _ from submodulePreimageHom_ker qV (LinearMap.ker α)] at hg
    change (Subgroup.topEquiv (G := G)).symm (g : G) ∈ (QuotientGroup.mk' (R.subgroupOf ⊤)).ker at hg
    rw [QuotientGroup.ker_mk'] at hg
    exact hEr r r.property ⟨g, hg⟩
  obtain ⟨b, hb⟩ := exists_scalarMixedPairing_of_central_values hcL hE π hπ ρ hρ hπker hρker eL
  refine ⟨b, fun r g hr hg => ?_⟩
  let rE : E := ⟨r, ⟨r, hr, rfl⟩⟩
  let gH : H := ⟨g, hg⟩
  have hπval : (π rE).toAdd = ⟨(qW r).toAdd, hr⟩ := Subtype.ext
    (coe_submodulePreimageMapHom_apply R qW (LinearMap.ker B) rE)
  have hρval : (ρ gH).toAdd = ⟨(qV g).toAdd, hg⟩ := rfl
  have h := hb rE gH
  rw [hπval, hρval] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.exists_binary_character_linear_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_character_linear_form

/-- info: 'Erdos1160.exists_radical_pairing_of_noncentral_elementary_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_radical_pairing_of_noncentral_elementary_four
