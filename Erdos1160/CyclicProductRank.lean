module

public import Erdos1160.GroupExtensionRank
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.IndexNormal

/-!
# Rank bounds from a product of two cyclic groups
-/

@[expose] public section

namespace Erdos1160

variable {G A B : Type*} [Group G] [Finite G] [Group A] [Group B] [IsCyclic A] [IsCyclic B]

/-- A finite group that embeds in a product of two cyclic groups has rank at most two. -/
theorem group_rank_le_two_of_injective_prod_of_isCyclic (f : G →* A × B)
    (hf : Function.Injective f) : Group.rank G ≤ 2 := by
  let g := (MonoidHom.fst A B).comp f
  let q : g.ker →* B := (MonoidHom.snd A B).comp (f.comp g.ker.subtype)
  have hq : Function.Injective q := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    apply Prod.ext
    · exact (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
    · exact hxy
  let : IsCyclic g.ker := isCyclic_of_injective q hq
  let : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  let : IsCyclic g.range := isCyclic_of_injective g.range.subtype g.range.subtype_injective
  have hk : Group.rank g.ker ≤ 1 := rank_le_one_of_isCyclic
  have hr : Group.rank g.range ≤ 1 := rank_le_one_of_isCyclic
  exact (rank_le_rank_ker_add_rank_range g).trans (Nat.add_le_add hk hr)

/-- If a subgroup of index dividing two embeds in a product of two cyclic
groups, every subgroup of the ambient group has rank at most three. -/
theorem group_rank_subgroup_le_three_of_index_dvd_two_injective_prod
    (D : Subgroup G) (hD : D.index ∣ 2) (f : D →* A × B) (hf : Function.Injective f)
    (K : Subgroup G) : Group.rank K ≤ 3 := by
  let : D.Normal :=
    ((Nat.dvd_prime Nat.prime_two).mp hD).elim Subgroup.normal_of_index_eq_one
      Subgroup.normal_of_index_eq_two
  let i : D.subgroupOf K →* D := K.subtype.subgroupComap D
  have hi : Function.Injective i := K.subtype.subgroupComap_injective D K.subtype_injective
  have hr : Group.rank (D.subgroupOf K) ≤ 2 :=
    group_rank_le_two_of_injective_prod_of_isCyclic (f.comp i) (hf.comp hi)
  exact (rank_subgroup_le_rank_subgroupOf_add_one_of_index_dvd_two D hD K).trans
    (Nat.add_le_add_right hr 1)

/-- A subgroup of index dividing two that embeds in two cyclic coordinates
gives a three-generator bound on every subgroup. -/
theorem group_rank_subgroup_le_three_of_index_dvd_two_injective_coordinates
    (D : Subgroup G) (hD : D.index ∣ 2) (f : D →* (Fin 2 → A))
    (hf : Function.Injective f) (K : Subgroup G) : Group.rank K ≤ 3 := by
  let e : (Fin 2 → A) ≃* A × A :=
    { (piFinTwoEquiv fun _ => A) with map_mul' := fun _ _ => rfl }
  exact group_rank_subgroup_le_three_of_index_dvd_two_injective_prod
    D hD (e.toMonoidHom.comp f) (e.injective.comp hf) K

/-- A finite group with a subgroup of index at most two that embeds into two
cyclic factors has rank at most three. -/
theorem group_rank_le_three_of_index_le_two_injective_prod
    (D : Subgroup G) (hD : D.index ≤ 2) (f : D →* A × B) (hf : Function.Injective f) :
    Group.rank G ≤ 3 := by
  have hi : D.index = 1 ∨ D.index = 2 := by
    have := D.index_ne_zero_of_finite
    omega
  have hd : D.index ∣ 2 := hi.elim (fun h => h.symm ▸ one_dvd _) (fun h => h.symm ▸ dvd_rfl)
  rw [← Group.rank_congr (Subgroup.topEquiv (G := G))]
  exact group_rank_subgroup_le_three_of_index_dvd_two_injective_prod D hd f hf ⊤

end Erdos1160

/-- info: 'Erdos1160.group_rank_le_two_of_injective_prod_of_isCyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.group_rank_le_two_of_injective_prod_of_isCyclic

/-- info: 'Erdos1160.group_rank_subgroup_le_three_of_index_dvd_two_injective_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.group_rank_subgroup_le_three_of_index_dvd_two_injective_coordinates

/-- info: 'Erdos1160.group_rank_le_three_of_index_le_two_injective_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.group_rank_le_three_of_index_le_two_injective_prod
