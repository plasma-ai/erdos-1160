module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Generator ranks in finite group extensions
-/

@[expose] public section

namespace Erdos1160

variable {G H : Type*} [Group G] [Group H]

/-- A finite tuple generating a group bounds its generator rank. -/
theorem rank_le_of_closure_range_eq_top [Group.FG G] {ι : Type*} [Finite ι]
    (x : ι → G) (hx : Subgroup.closure (Set.range x) = ⊤) :
    Group.rank G ≤ Nat.card ι := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := Finset.univ.image x
  have hS : (S : Set G) = Set.range x := by simp [S]
  exact (Group.rank_le (hS.symm ▸ hx)).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Nat.card_eq_fintype_card]))

/-- The generators of the kernel and lifts of generators of the image generate the domain. -/
theorem rank_le_rank_ker_add_rank_range [Finite G] (f : G →* H) :
    Group.rank G ≤ Group.rank f.ker + Group.rank f.range := by
  classical
  let q := f.rangeRestrict
  have hq : Function.Surjective q := f.rangeRestrict_surjective
  obtain ⟨A, hAcard, hA⟩ := Group.rank_spec f.ker
  obtain ⟨B, hBcard, hB⟩ := Group.rank_spec f.range
  let lift (b : f.range) : G := (hq b).choose
  have hlift (b : f.range) : q (lift b) = b := (hq b).choose_spec
  let A₀ := A.image f.ker.subtype
  let B₀ := B.image lift
  let S := A₀ ∪ B₀
  have hAker : Subgroup.closure (A₀ : Set G) = f.ker := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hA, Subgroup.map_top, Subgroup.range_subtype]
  have hker : q.ker ≤ Subgroup.closure (S : Set G) := by
    change f.rangeRestrict.ker ≤ _
    rw [MonoidHom.ker_rangeRestrict, ← hAker]
    exact Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hBimage : q '' (B₀ : Set G) = (B : Set f.range) := by
    simp only [B₀, Finset.coe_image, Set.image_image, hlift, Set.image_id']
  have hmap : (Subgroup.closure (S : Set G)).map q = ⊤ := by
    apply top_unique
    rw [MonoidHom.map_closure, ← hB, ← hBimage]
    exact Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))
  have hS : Subgroup.closure (S : Set G) = ⊤ := by
    have h := congrArg (Subgroup.comap q) hmap
    rwa [Subgroup.comap_map_eq_self hker, Subgroup.comap_top] at h
  exact (Group.rank_le hS).trans
    ((Finset.card_union_le A₀ B₀).trans (add_le_add (Finset.card_image_le.trans_eq hAcard)
      (Finset.card_image_le.trans_eq hBcard)))

/-- A finite cyclic group has generator rank at most one. -/
theorem rank_le_one_of_isCyclic [Finite G] [IsCyclic G] : Group.rank G ≤ 1 := by
  classical
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have hgen : Subgroup.closure ((({x} : Finset G) : Set G)) = ⊤ := by
    simpa only [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] using hx
  exact (Group.rank_le hgen).trans_eq (Finset.card_singleton x)

/-- Subgroups gain at most one generator over their intersection with a
normal subgroup of index dividing two. -/
theorem rank_subgroup_le_rank_subgroupOf_add_one_of_index_dvd_two [Finite G]
    (C : Subgroup G) [C.Normal] (hC : C.index ∣ 2) (K : Subgroup G) :
    Group.rank K ≤ Group.rank (C.subgroupOf K) + 1 := by
  have hc : Nat.card (G ⧸ C) ∣ 2 := C.index_eq_card ▸ hC
  let : IsCyclic (G ⧸ C) := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hc with hone | htwo
    · let : Subsingleton (G ⧸ C) := (Nat.card_eq_one_iff_unique.mp hone).1
      infer_instance
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card htwo
  let q := (QuotientGroup.mk' C).comp K.subtype
  let : IsCyclic q.range :=
    isCyclic_of_injective q.range.subtype q.range.subtype_injective
  have hk : q.ker = C.subgroupOf K := by
    change ((QuotientGroup.mk' C).comp K.subtype).ker = C.comap K.subtype
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact (rank_le_rank_ker_add_rank_range q).trans
    (add_le_add (Subgroup.rank_congr hk).le rank_le_one_of_isCyclic)

/-- A homomorphism to a cyclic group with cyclic kernel gives every subgroup
of its finite domain at most two generators. -/
theorem rank_subgroup_le_two_of_cyclic_ker [Finite G] (f : G →* H)
    [IsCyclic H] [IsCyclic f.ker] (K : Subgroup G) : Group.rank K ≤ 2 := by
  let q := f.comp K.subtype
  let k : q.ker →* f.ker := (K.subtype.comp q.ker.subtype).codRestrict f.ker
    fun x => x.property
  have hk : Function.Injective k := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : G)) h))
  let : IsCyclic q.ker := isCyclic_of_injective k hk
  let : Finite q.range := Finite.of_surjective q.rangeRestrict q.rangeRestrict_surjective
  let : IsCyclic q.range :=
    isCyclic_of_injective q.range.subtype q.range.subtype_injective
  exact (rank_le_rank_ker_add_rank_range q).trans
    (add_le_add rank_le_one_of_isCyclic rank_le_one_of_isCyclic)

/-- Every subgroup of a finite group with a cyclic normal subgroup of index
dividing two has at most two generators. -/
theorem rank_subgroup_le_two_of_cyclic_index_dvd_two [Finite G]
    (C : Subgroup G) [C.Normal] [IsCyclic C] (hC : C.index ∣ 2) (K : Subgroup G) :
    Group.rank K ≤ 2 := by
  let i : C.subgroupOf K →* C := (K.subtype.comp (C.subgroupOf K).subtype).codRestrict C
    fun x => x.property
  have hi : Function.Injective i :=
    fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : C => (z : G)) h))
  let : IsCyclic (C.subgroupOf K) := isCyclic_of_injective i hi
  exact (rank_subgroup_le_rank_subgroupOf_add_one_of_index_dvd_two C hC K).trans
    (Nat.add_le_add_right rank_le_one_of_isCyclic 1)

end Erdos1160

/-- info: 'Erdos1160.rank_le_of_closure_range_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_le_of_closure_range_eq_top

/-- info: 'Erdos1160.rank_le_rank_ker_add_rank_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_le_rank_ker_add_rank_range

/-- info: 'Erdos1160.rank_le_one_of_isCyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_le_one_of_isCyclic

/-- info: 'Erdos1160.rank_subgroup_le_rank_subgroupOf_add_one_of_index_dvd_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_le_rank_subgroupOf_add_one_of_index_dvd_two

/-- info: 'Erdos1160.rank_subgroup_le_two_of_cyclic_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_le_two_of_cyclic_ker

/-- info: 'Erdos1160.rank_subgroup_le_two_of_cyclic_index_dvd_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_le_two_of_cyclic_index_dvd_two
