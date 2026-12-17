module

public import Erdos1160.ExponentTwoLayerChildren

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

/-- A surjection with kernel in the next layer preserves the binary layer space. -/
theorem exists_exponentTwoLayerSpace_equiv_of_surjective
    {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (R : Subgroup G) [R.Normal] (S : Subgroup H) [S.Normal]
    (hRS : R.map f = S) (hker : f.ker ≤ exponentTwoLayer R) :
    ∃ e : ExponentTwoLayerSpace R ≃ₗ[ZMod 2] ExponentTwoLayerSpace S,
      ∀ r : R, e (Additive.ofMul (QuotientGroup.mk' ((exponentTwoLayer R).subgroupOf R) r)) =
        Additive.ofMul (QuotientGroup.mk' ((exponentTwoLayer S).subgroupOf S)
          ⟨f r, hRS ▸ mem_map_of_mem f r.property⟩) := by
  let r : R →* S := (f.comp R.subtype).codRestrict S (fun x => hRS ▸ mem_map_of_mem f x.property)
  let q := QuotientGroup.mk' ((exponentTwoLayer S).subgroupOf S)
  let π := q.comp r
  have hr : Function.Surjective r := by
    intro s
    obtain ⟨x, hx, he⟩ := (show (s : H) ∈ R.map f from hRS.symm ▸ s.property)
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hπ : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp hr
  have hmap : (exponentTwoLayer R).map f = exponentTwoLayer S := by
    rw [exponentTwoLayer_map R f hf, hRS]
  have hπker : π.ker = (exponentTwoLayer R).subgroupOf R := by
    ext x
    change r x ∈ q.ker ↔ (x : G) ∈ exponentTwoLayer R
    rw [QuotientGroup.ker_mk']
    change f x ∈ exponentTwoLayer S ↔ (x : G) ∈ exponentTwoLayer R
    rw [← hmap]
    change (x : G) ∈ ((exponentTwoLayer R).map f).comap f ↔ _
    rw [Subgroup.comap_map_eq_self hker]
  let m : ExponentTwoLayerQuotient R ≃* ExponentTwoLayerQuotient S :=
    (QuotientGroup.quotientMulEquivOfEq hπker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  let a : ExponentTwoLayerSpace R ≃+ ExponentTwoLayerSpace S := m.toAdditive
  refine ⟨LinearEquiv.ofBijective (a.toAddMonoidHom.toZModLinearMap 2) a.bijective, fun x => ?_⟩
  change Additive.ofMul (m (QuotientGroup.mk x)) = Additive.ofMul (π x)
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end Erdos1160

/-- info: 'Erdos1160.exists_exponentTwoLayerSpace_equiv_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_exponentTwoLayerSpace_equiv_of_surjective
