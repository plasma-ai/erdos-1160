module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable

import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# The solvable radical of a finite group
-/

@[expose] public section

namespace Erdos1160

/-- The preimage of a solvable subgroup under quotient by a solvable normal
subgroup is solvable. -/
theorem isSolvable_comap_quotient_mk' {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (L : Subgroup (G ⧸ N)) [Group.IsSolvable L] :
    Group.IsSolvable (L.comap (QuotientGroup.mk' N)) := by
  let π := QuotientGroup.mk' N
  let f : N →* L.comap π := Subgroup.inclusion (QuotientGroup.le_comap_mk' N L)
  let g : L.comap π →* L := π.subgroupComap L
  apply Group.isSolvable_of_ker_le_range f g
  intro x hx
  have hxq : π (x : G) = 1 :=
    congrArg (fun y : L => (y : G ⧸ N)) (MonoidHom.mem_ker.mp hx)
  have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).mp hxq
  exact ⟨⟨x, hxN⟩, Subtype.ext rfl⟩

private theorem isSolvable_sup_of_normal_left {G : Type*} [Group G]
    (N L : Subgroup G) [N.Normal] [Group.IsSolvable N] [Group.IsSolvable L] :
    Group.IsSolvable (N ⊔ L : Subgroup G) := by
  let π := QuotientGroup.mk' N
  let : Group.IsSolvable (L.map π) := Group.isSolvable_of_surjective (π.subgroupMap_surjective L)
  have h := isSolvable_comap_quotient_mk' N (L.map π)
  rwa [QuotientGroup.comap_map_mk'] at h

/-- Every finite group has a solvable normal subgroup that contains every
solvable normal subgroup. -/
theorem exists_largest_solvable_normal_subgroup {G : Type*} [Group G] [Finite G] :
    ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧
      ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ R := by
  let A : Set (Subgroup G) := {N | N.Normal ∧ Group.IsSolvable N}
  have hne : A.Nonempty := ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨R, hmax⟩ := (Set.toFinite A).exists_maximal hne
  have hR : R.Normal ∧ Group.IsSolvable R := hmax.prop
  let : R.Normal := hR.1
  let : Group.IsSolvable R := hR.2
  refine ⟨R, hR.1, hR.2, fun N hN hsolv => ?_⟩
  have hsup : R ⊔ N ∈ A := ⟨inferInstance, isSolvable_sup_of_normal_left R N⟩
  exact le_sup_right.trans (hmax.le_of_ge hsup le_sup_left)

/-- The largest solvable normal subgroup of a finite group. -/
noncomputable def solvableRadical (G : Type*) [Group G] [Finite G] : Subgroup G :=
  (exists_largest_solvable_normal_subgroup (G := G)).choose

instance solvableRadical_normal (G : Type*) [Group G] [Finite G] : (solvableRadical G).Normal :=
  (exists_largest_solvable_normal_subgroup (G := G)).choose_spec.1

instance solvableRadical_isSolvable (G : Type*) [Group G] [Finite G] :
    Group.IsSolvable (solvableRadical G) :=
  (exists_largest_solvable_normal_subgroup (G := G)).choose_spec.2.1

/-- Every solvable normal subgroup lies in the solvable radical. -/
theorem le_solvableRadical {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] : N ≤ solvableRadical G :=
  (exists_largest_solvable_normal_subgroup (G := G)).choose_spec.2.2 N inferInstance inferInstance

/-- The quotient by the solvable radical has trivial solvable normal subgroups. -/
theorem quotient_solvableRadical_no_solvable_normal_subgroup
    (G : Type*) [Group G] [Finite G] :
    ∀ L : Subgroup (G ⧸ solvableRadical G), L.Normal → Group.IsSolvable L → L = ⊥ := by
  intro L hL hsolv
  let R := solvableRadical G
  let π := QuotientGroup.mk' R
  let : Group.IsSolvable (L.comap π) := isSolvable_comap_quotient_mk' R L
  have hpre : L.comap π = R :=
    le_antisymm (le_solvableRadical (L.comap π)) (QuotientGroup.le_comap_mk' R L)
  calc
    L = (L.comap π).map π := (Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective R) L).symm
    _ = ⊥ := by rw [hpre, QuotientGroup.map_mk'_self]

end Erdos1160

/-- info: 'Erdos1160.quotient_solvableRadical_no_solvable_normal_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.quotient_solvableRadical_no_solvable_normal_subgroup
