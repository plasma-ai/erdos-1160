module

public import Erdos1160.HigmanOrdinaryLeadingPairing
public import Erdos1160.FrattiniQuotientStructure

import Mathlib.GroupTheory.Nilpotent

/-!
# The ordinary leading layer and its spanning commutators
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

local notation "𝔽₂" => ZMod 2

/-- For a finite 2-group, the denominator in the ordinary second layer is
the third lower central subgroup joined with the Frattini of the derived subgroup. -/
theorem ordinaryLeadingDenominator_eq {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    exponentTwoLayer (commutator G) =
      (⊤ : Subgroup G).lowerCentralSeries 2 ⊔ (frattini (commutator G)).map (commutator G).subtype := by
  let D := commutator G
  have hγ : (⊤ : Subgroup G).lowerCentralSeries 2 = ⁅D, ⊤⁆ := by
    change (⊤ : Subgroup G).lowerCentralSeries (1 + 1) = _
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
  rw [hγ]
  let F := (frattini D).map D.subtype
  have hsub : ⁅D, ⊤⁆ ⊔ F ≤ D := sup_le (commutator_le_left D ⊤) (map_subtype_le _)
  let : (⁅D, ⊤⁆ ⊔ F).Normal := commutator_top_right_le_iff.mp
    ((commutator_mono hsub le_rfl).trans le_sup_left)
  change exponentTwoLayer D = ⁅D, ⊤⁆ ⊔ F
  apply le_antisymm
  · apply sup_le le_sup_left (normalClosure_le_normal _)
    rintro _ ⟨x, hx, rfl⟩
    let a : D := ⟨x, hx⟩
    exact mem_sup_right ⟨a ^ 2, (exponentTwoLayer_top_eq_frattini (hG.to_subgroup D)).le
      (square_mem_exponentTwoLayer (mem_top a)), rfl⟩
  · apply sup_le le_sup_left
    change (frattini D).map D.subtype ≤ exponentTwoLayer D
    rw [Subgroup.map_le_iff_le_comap]
    let q := QuotientGroup.mk' (exponentTwoLayer D)
    have hq : exponentTwoLayer D = q.ker := (QuotientGroup.ker_mk' _).symm
    rw [hq, ← exponentTwoLayer_top_eq_frattini (hG.to_subgroup D)]
    change exponentTwoLayer (⊤ : Subgroup D) ≤ (q.comp D.subtype).ker
    exact exponentTwoLayer_top_le_ker _ (fun x y =>
      mem_center_iff.mp (exponentTwoLayer_quotient_central D (mem_map_of_mem q y.property)) (q x))
      (fun x => exponentTwoLayer_quotient_square D (mem_map_of_mem q x.property))

/-- The values of any leading pairing representing the group commutator
span the ordinary second layer. -/
theorem ordinaryLeadingCommutatorPairing_span_eq_top {G : Type*} [Group G]
    (β : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G)
    (hβ : ∀ x y : G, β (firstClass x) (firstClass y) = ordinaryCommutatorClass x y) :
    Submodule.span 𝔽₂ (Set.range fun p : FirstSpace G × FirstSpace G => β p.1 p.2) = ⊤ := by
  let D := commutator G
  let N := (exponentTwoLayer D).subgroupOf D
  let q : D →* ExponentTwoLayerQuotient D := QuotientGroup.mk' N
  let S := Submodule.span 𝔽₂ (Set.range fun p : FirstSpace G × FirstSpace G => β p.1 p.2)
  let A : Subgroup D := S.toAddSubgroup.toSubgroup.comap q
  have hA : D ≤ A.map D.subtype := by
    refine (commutator_eq_closure G).le.trans ?_
    rw [Subgroup.closure_le]
    intro z hz
    obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.mp hz
    refine ⟨⟨⁅x, y⁆, commutator_mem_commutator (mem_top x) (mem_top y)⟩, ?_, rfl⟩
    change ordinaryCommutatorClass x y ∈ S
    rw [← hβ]
    exact Submodule.subset_span ⟨(firstClass x, firstClass y), rfl⟩
  change S = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N v.toMul
  obtain ⟨y, hy, he⟩ := hA x.property
  have hxy : y = x := Subtype.ext he
  have hxA : x ∈ A := hxy ▸ hy
  change Additive.ofMul (q x) ∈ S at hxA
  have hv : Additive.ofMul (q x) = v := congrArg Additive.ofMul hx
  exact hv ▸ hxA

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.ordinaryLeadingDenominator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinaryLeadingDenominator_eq

/-- info: 'Erdos1160.Higman.ordinaryLeadingCommutatorPairing_span_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinaryLeadingCommutatorPairing_span_eq_top
