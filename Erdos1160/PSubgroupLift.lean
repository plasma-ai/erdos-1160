module

public import Mathlib.GroupTheory.Sylow

/-!
# Lifting a p-subgroup under a surjective homomorphism

A Sylow subgroup of the preimage surjects onto the original p-subgroup.
-/

@[expose] public section

namespace Erdos1160

/-- Every p-subgroup of the codomain of a finite surjection is the image
of a p-subgroup of its domain. -/
theorem exists_pSubgroup_map_eq_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G]
    {p : ℕ} [Fact p.Prime] (f : G →* Q) (hf : Function.Surjective f) (H : Subgroup Q)
    (hH : IsPGroup p H) : ∃ K : Subgroup G, IsPGroup p K ∧ K.map f = H := by
  let A := H.comap f
  let r : A →* H := (f.comp A.subtype).codRestrict H (fun x => x.property)
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨x, hx⟩ := hf (y : Q)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change f x ∈ H
    exact hx ▸ y.property
  let P : Sylow p A := default
  refine ⟨(P : Subgroup A).map A.subtype, P.isPGroup'.map A.subtype, ?_⟩
  have hP : (P : Subgroup A).map r = ⊤ :=
    ((P.mapSurjective hr).is_maximal' (hH.to_subgroup ⊤) le_top).symm
  have hcomp : f.comp A.subtype = H.subtype.comp r := rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hP, Subgroup.map_top, H.range_subtype]

end Erdos1160

/-- info: 'Erdos1160.exists_pSubgroup_map_eq_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_pSubgroup_map_eq_of_surjective
