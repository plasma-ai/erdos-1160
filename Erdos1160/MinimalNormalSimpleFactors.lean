module

public import Erdos1160.CenterlessMinimalNormalProduct
public import Erdos1160.CharacteristicSocle
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Simple factors inside a minimal normal subgroup

When the socle is the full group, every normal subgroup of a minimal
normal factor is normalized by all the minimal normal factors.
-/

@[expose] public section

namespace Erdos1160

/-- Every minimal normal subgroup of a group equal to its socle is simple. -/
theorem IsMinimalNormalSubgroup.isSimpleGroup_of_socle_eq_top
    {G : Type*} [Group G] {N : Subgroup G} (hN : IsMinimalNormalSubgroup N)
    (hs : socle G = ⊤) : IsSimpleGroup N := by
  refine Subgroup.isSimpleGroup_iff.mpr ⟨hN.prop.2, ?_⟩
  intro K hKN hnormal
  by_cases hK : K = ⊥
  · exact Or.inl hK
  have hle : socle G ≤ Subgroup.normalizer (K : Set G) := by
    apply sSup_le
    intro M hM
    have hmin : IsMinimalNormalSubgroup M := hM
    by_cases heq : M = N
    · subst M
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mp hnormal
    · exact ((hmin.le_centralizer_of_ne hN heq).trans (Subgroup.centralizer_le hKN)).trans
        (Subgroup.centralizer_le_normalizer _)
  rw [hs] at hle
  exact Or.inr (hN.eq_of_le ⟨Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp hle), hK⟩ hKN)

/-- A characteristic subgroup of a minimal normal subgroup is trivial or full. -/
theorem IsMinimalNormalSubgroup.eq_bot_or_eq_top_of_characteristic
    {G : Type*} [Group G] {N : Subgroup G} (hN : IsMinimalNormalSubgroup N)
    (K : Subgroup N) (hchar : K.Characteristic) : K = ⊥ ∨ K = ⊤ := by
  by_cases hK : K = ⊥
  · exact Or.inl hK
  let : N.Normal := hN.prop.1
  let : K.Characteristic := hchar
  have hmap : K.map N.subtype ≠ ⊥ :=
    fun h => hK ((Subgroup.map_eq_bot_iff_of_injective K N.subtype_injective).mp h)
  apply Or.inr
  apply Subgroup.map_injective N.subtype_injective
  rw [Subgroup.map_top, N.range_subtype]
  exact hN.eq_of_le ⟨inferInstance, hmap⟩ (Subgroup.map_subtype_le K)

/-- A finite minimal normal subgroup equals its own socle. -/
theorem IsMinimalNormalSubgroup.socle_eq_top
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} (hN : IsMinimalNormalSubgroup N) :
    socle N = ⊤ :=
  socle_eq_top_of_no_proper_characteristic N hN.eq_bot_or_eq_top_of_characteristic

/-- Each internal minimal normal subgroup of a minimal normal subgroup of
a radical-free finite group is nonabelian and simple. -/
theorem IsMinimalNormalSubgroup.simple_nonabelian_factors_of_radical_free
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} (hN : IsMinimalNormalSubgroup N)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    {M : Subgroup N} (hM : IsMinimalNormalSubgroup M) :
    IsSimpleGroup M ∧ ¬ IsMulCommutative M := by
  let : N.Normal := hN.prop.1
  refine ⟨hM.isSimpleGroup_of_socle_eq_top hN.socle_eq_top, ?_⟩
  intro hcomm
  let : IsMulCommutative M := hcomm
  exact hM.prop.2 (normal_subgroup_no_solvable_normal_subgroup hrad N M hM.prop.1 inferInstance)

/-- A minimal normal subgroup of a finite group with trivial solvable radical
is the product of its internal minimal normal subgroups. -/
noncomputable def minimalNormalPiMulEquivSelfOfRadicalFree
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} (hN : IsMinimalNormalSubgroup N)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    (∀ M : {M : Subgroup N // IsMinimalNormalSubgroup M}, (M.val : Subgroup N)) ≃* N := by
  letI : N.Normal := hN.prop.1
  exact (minimalNormalPiMulEquivSocle (normal_subgroup_no_solvable_normal_subgroup hrad N)).trans
    ((MulEquiv.subgroupCongr hN.socle_eq_top).trans Subgroup.topEquiv)

end Erdos1160

/-- info: 'Erdos1160.IsMinimalNormalSubgroup.isSimpleGroup_of_socle_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.IsMinimalNormalSubgroup.isSimpleGroup_of_socle_eq_top

/-- info: 'Erdos1160.IsMinimalNormalSubgroup.simple_nonabelian_factors_of_radical_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.IsMinimalNormalSubgroup.simple_nonabelian_factors_of_radical_free

/-- info: 'Erdos1160.minimalNormalPiMulEquivSelfOfRadicalFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.minimalNormalPiMulEquivSelfOfRadicalFree
