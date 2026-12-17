module

public import Erdos1160.SylowCore

/-!
# The index-four normalizer case at order four hundred thirty-two

The core of the normalizer has index dividing twenty-four. Its intersection
with a subgroup of order nine is therefore nontrivial. The largest normal
three-subgroup of the core is characteristic and gives a normal
three-subgroup of the original group.
-/

@[expose] public section

namespace Erdos1160

/-- A subgroup of order nine with an index-four normalizer forces a nontrivial
normal three-subgroup of the ambient group. -/
theorem exists_normal_nontrivial_three_subgroup_of_card_nine_normalizer_index_four
    {G : Type*} [Group G] [Finite G] (R : Subgroup G) (hR : Nat.card R = 9)
    (hindex : (Subgroup.normalizer (R : Set G)).index = 4) :
    ∃ N : Subgroup G, N.Normal ∧ IsPGroup 3 N ∧ N ≠ ⊥ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let H := Subgroup.normalizer (R : Set G)
  let K := H.normalCore
  have hi : K.index ∣ 24 := by
    have h := card_core_quotient_dvd_factorial H
    rw [← H.normalCore.index_eq_card, hindex] at h
    exact h
  let T := R.subgroupOf K
  have hTnormal : T.Normal := Subgroup.normal_subgroupOf_of_le_normalizer H.normalCore_le
  have hRp : IsPGroup 3 R := IsPGroup.of_card (n := 2) hR
  have hTp : IsPGroup 3 T := hRp.comap_subtype
  have hTne : T ≠ ⊥ := by
    intro h
    have hdis : Disjoint R K := Subgroup.subgroupOf_eq_bot.mp h
    have hKR : K.subgroupOf R = ⊥ := Subgroup.subgroupOf_eq_bot.mpr hdis.symm
    have hrel : K.relIndex R = 9 := by
      change (K.subgroupOf R).index = 9
      rw [hKR, Subgroup.index_bot, hR]
    have hd : 9 ∣ K.index := hrel ▸ K.relIndex_dvd_index_of_normal R
    exact (by decide : ¬ 9 ∣ 24) (hd.trans hi)
  let C : Set (Subgroup K) := {U | U.Normal ∧ IsPGroup 3 U}
  let S := sSup C
  have hSp : IsPGroup 3 S :=
    Sylow.sSup_of_normal C (fun _ h => h.2) (fun _ h => h.1)
  have hTS : T ≤ S := le_sSup (show T ∈ C from ⟨hTnormal, hTp⟩)
  let : S.Characteristic := Subgroup.characteristic_iff_map_le.mpr fun f => by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sSup_le
    intro U hU
    exact Subgroup.map_le_iff_le_comap.mp
      (le_sSup (show U.map f.toMonoidHom ∈ C from ⟨hU.1.map _ f.surjective, hU.2.map _⟩))
  refine ⟨S.map K.subtype, inferInstance, hSp.map K.subtype, ?_⟩
  intro h
  have hS : S = ⊥ :=
    Subgroup.map_injective K.subtype_injective (h.trans (Subgroup.map_bot _).symm)
  exact hTne (le_bot_iff.mp (hS ▸ hTS))

/--
info: 'Erdos1160.exists_normal_nontrivial_three_subgroup_of_card_nine_normalizer_index_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_nontrivial_three_subgroup_of_card_nine_normalizer_index_four

end Erdos1160
