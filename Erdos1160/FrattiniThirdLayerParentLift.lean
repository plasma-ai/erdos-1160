module

public import Erdos1160.FrattiniSquareParentLayer
import all Erdos1160.FrattiniSquareParentLayer
import all Erdos1160.FrattiniSquareParent

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An index-two subgroup with the full square layer in the class-two quotient
lifts to an index-two subgroup with the same Frattini subgroup upstairs. -/
theorem exists_frattini_parent_of_third_layer_quotient
    {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (T : Subgroup G) [T.Normal] (hT : T = exponentTwoLayer (frattini G))
    (J : Subgroup (G ⧸ T)) (hi : J.index = 2)
    (hj : (frattini J).map J.subtype = frattini (G ⧸ T)) :
    ∃ H : Subgroup G, H.index = 2 ∧ (frattini H).map H.subtype = frattini G := by
  let q := QuotientGroup.mk' T
  let H := J.comap q
  have hH : H.index = 2 := (J.index_comap_of_surjective (QuotientGroup.mk'_surjective T)).trans hi
  let : H.Normal := H.normal_of_index_eq_two hH
  let C := (frattini H).map H.subtype
  let : C.Normal := ConjAct.normal_of_characteristic_of_normal
  have hC : C ≤ frattini G := by
    change (frattini H).map H.subtype ≤ frattini G
    rw [frattini_eq_square_closure (hp.to_subgroup H), MonoidHom.map_closure]
    apply (closure_le _).2
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hp (x : G)
  let f : H →* J := (q.comp H.subtype).codRestrict J fun x => x.property
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective T x
    exact ⟨⟨g,hx⟩,rfl⟩
  have hmap : C.map q = (frattini G).map q := by
    change ((frattini H).map H.subtype).map q = _
    rw [map_map, show q.comp H.subtype = J.subtype.comp f from rfl, ← map_map,
      map_frattini_of_surjective_isPGroup_two (hp.to_subgroup H) f hf, hj,
      map_frattini_of_surjective_isPGroup_two hp q (QuotientGroup.mk'_surjective T)]
  have hsup : C ⊔ exponentTwoLayer (frattini G) = frattini G := by
    have hh := congrArg (fun S : Subgroup (G ⧸ T) => S.comap q) hmap
    change (C.map q).comap q = ((frattini G).map q).comap q at hh
    rw [comap_map_eq, comap_map_eq, show q.ker = T from QuotientGroup.ker_mk' T, hT,
      sup_eq_left.mpr (exponentTwoLayer_le (frattini G))] at hh
    exact hh
  obtain ⟨t, ht⟩ := ((hp.to_subgroup (frattini G)).to_quotient (C.subgroupOf (frattini G))).exists_card_eq
  exact ⟨H, hH, eq_of_sup_relative_frattini hp t hC ht hsup⟩

end Erdos1160
