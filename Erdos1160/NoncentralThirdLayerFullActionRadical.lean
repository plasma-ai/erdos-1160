module

public import Erdos1160.NoncentralThirdLayerFullActionPairing
public import Erdos1160.NoncentralElementaryThirdLayerFourForm
public import Erdos1160.SubmodulePreimageHom

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem exists_local_scalarMixedPairing_of_central_values
    {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup V] [Module (ZMod 2) V]
    {E H L : Subgroup G} (hEH : E ≤ H) (hLH : L ≤ H) (hcent : L ≤ center G) (hcomm : ⁅E, H⁆ ≤ L)
    (π : E →* Multiplicative W) (hπ : Function.Surjective π)
    (ρ : H →* Multiplicative V) (hρ : Function.Surjective ρ)
    (hπker : ∀ r ∈ π.ker, ∀ h : H, Commute (r : G) (h : G))
    (hρker : ∀ h ∈ ρ.ker, ∀ r : E, Commute (r : G) (h : G))
    (e : L ≃* Multiplicative (ZMod 2)) :
    ∃ b : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2, ∀ (r : E) (h : H),
      ((e.symm (Multiplicative.ofAdd (b (π r).toAdd (ρ h).toAdd))) : G) = ⁅(r : G), (h : G)⁆ := by
  let E' := E.subgroupOf H
  let L' := L.subgroupOf H
  let eE : E' ≃* E := subgroupOfEquivOfLe hEH
  let eL : L' ≃* L := subgroupOfEquivOfLe hLH
  let π' := π.comp eE.toMonoidHom
  let ρ' := ρ.comp (Subgroup.topEquiv (G := H)).toMonoidHom
  have hc : L' ≤ center H := by
    intro x hx
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp (hcent hx) (y : G))
  have he : ⁅E', ⊤⁆ ≤ L' := by
    apply commutator_le.mpr
    intro x hx y _
    exact hcomm (commutator_mem_commutator hx y.property)
  have hp (x : E') (hx : x ∈ π'.ker) (y : (⊤ : Subgroup H)) : Commute (x : H) (y : H) :=
    Subtype.ext (hπker (eE x) hx y).eq
  have hq (y : (⊤ : Subgroup H)) (hy : y ∈ ρ'.ker) (x : E') : Commute (x : H) (y : H) :=
    Subtype.ext (hρker y hy (eE x)).eq
  obtain ⟨b, hb⟩ := exists_scalarMixedPairing_of_central_values hc he π' (hπ.comp eE.surjective)
    ρ' (hρ.comp Subgroup.topEquiv.surjective) hp hq (eL.trans e)
  refine ⟨b, fun r h => ?_⟩
  have hLift := congrArg (fun x : H => (x : G)) (hb (eE.symm r) ⟨h, mem_top h⟩)
  have hπ' : π' (eE.symm r) = π r := congrArg π (eE.apply_symm_apply r)
  simp only [hπ'] at hLift
  exact hLift

/-- On the radical of the second-layer commutator form and the centralizer
of a fully active third layer, the remaining mixed action is binary. -/
theorem exists_full_thirdLayer_action_radical_pairing {U : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let W := ExponentTwoLayerSpace R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let qW : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
    let qV : G →* Multiplicative V :=
      (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    Nat.card L = 2 → K ⊓ center G ≤ L →
    ∀ (e : L.subgroupOf R ≃* Multiplicative (ZMod 2)) (B : LinearMap.BilinForm (ZMod 2) W)
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      (∀ r s : R, B (qW r).toAdd (qW s).toAdd = (e ⟨⁅r, s⁆, hmem r s⟩).toAdd) →
    ∀ (A : V →ₗ[ZMod 2] U),
      (∀ g : G, (qV g).toAdd ∈ A.ker ↔ ∀ z ∈ K, Commute g z) →
    ∀ eL : L ≃* Multiplicative (ZMod 2),
      ∃ b : B.ker →ₗ[ZMod 2] A.ker →ₗ[ZMod 2] ZMod 2,
        ∀ (r : R) (g : G) (hr : (qW r).toAdd ∈ B.ker) (hg : (qV g).toAdd ∈ A.ker),
          ((eL.symm (Multiplicative.ofAdd (b ⟨(qW r).toAdd, hr⟩ ⟨(qV g).toAdd, hg⟩))) : G) = ⁅(r : G), g⁆ := by
  dsimp only
  intro hL hfix e B hmem hB A hA eL
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let W := ExponentTwoLayerSpace R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let qW : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  let qV : G →* Multiplicative V :=
    (QuotientGroup.mk' (R.subgroupOf ⊤)).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  let E := (B.ker.toAddSubgroup.toSubgroup.comap qW).map R.subtype
  let H := A.ker.toAddSubgroup.toSubgroup.comap qV
  let π := submodulePreimageMapHom R qW B.ker
  let ρ := submodulePreimageHom qV A.ker
  have hπ := submodulePreimageMapHom_surjective R qW (QuotientGroup.mk'_surjective _) B.ker
  have hqV : Function.Surjective qV :=
    (QuotientGroup.mk'_surjective _).comp (Subgroup.topEquiv (G := G)).symm.surjective
  have hρ := submodulePreimageHom_surjective qV hqV A.ker
  have hcL := normal_card_two_le_center L hL
  have hCK (r : R) (z : G) (hz : z ∈ K) : Commute (r : G) z :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z, hz⟩
  have hHr (g : G) (hg : g ∈ H) : ∀ z ∈ K, Commute g z := (hA g).mp hg
  have hRH : R ≤ H := fun r hr => (hA r).mpr (hCK ⟨r, hr⟩)
  have hLH : L ≤ H := (exponentTwoLayer_le K).trans ((exponentTwoLayer_le R).trans hRH)
  have hEH : E ≤ H := (map_subtype_le _).trans hRH
  have hEr (r : G) (hr : r ∈ E) (s : R) : Commute r (s : G) := by
    obtain ⟨y, hy, rfl⟩ := hr
    exact (secondLayer_quotient_mem_ker_form_iff_commute e B hmem hB y).mp hy s
  have hcomm : ⁅E, H⁆ ≤ L := by
    apply commutator_le.mpr
    intro r hr g hg
    let rR : R := ⟨r, map_subtype_le _ hr⟩
    rw [← commutatorElement_inv]
    exact L.inv_mem (mixed_commutator_mem_fourth_of_full_thirdLayer_action hL hfix rR (hEr r hr)
      g (hHr g hg))
  have hπker (r : E) (hr : r ∈ π.ker) (g : H) : Commute (r : G) (g : G) := by
    rw [show π.ker = _ from submodulePreimageMapHom_ker R qW B.ker] at hr
    change (r : G) ∈ qW.ker.map R.subtype at hr
    obtain ⟨y, hy, he⟩ := hr
    change y ∈ (QuotientGroup.mk' (K.subgroupOf R)).ker at hy
    rw [QuotientGroup.ker_mk'] at hy
    have he' : (y : G) = (r : G) := he
    rw [← he']
    exact (hHr g g.property y hy).symm
  have hρker (g : H) (hg : g ∈ ρ.ker) (r : E) : Commute (r : G) (g : G) := by
    rw [show ρ.ker = _ from submodulePreimageHom_ker qV A.ker] at hg
    change (Subgroup.topEquiv (G := G)).symm (g : G) ∈ (QuotientGroup.mk' (R.subgroupOf ⊤)).ker at hg
    rw [QuotientGroup.ker_mk'] at hg
    exact hEr r r.property ⟨g, hg⟩
  obtain ⟨b, hb⟩ := exists_local_scalarMixedPairing_of_central_values hEH hLH hcL hcomm
    π hπ ρ hρ hπker hρker eL
  refine ⟨b, fun r g hr hg => ?_⟩
  let rE : E := ⟨r, ⟨r, hr, rfl⟩⟩
  let gH : H := ⟨g, hg⟩
  have hπval : (π rE).toAdd = ⟨(qW r).toAdd, hr⟩ := Subtype.ext
    (coe_submodulePreimageMapHom_apply R qW B.ker rE)
  have hρval : (ρ gH).toAdd = ⟨(qV g).toAdd, hg⟩ := rfl
  have h := hb rE gH
  rw [hπval, hρval] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.exists_full_thirdLayer_action_radical_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_full_thirdLayer_action_radical_pairing
