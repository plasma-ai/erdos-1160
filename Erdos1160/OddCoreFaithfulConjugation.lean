module

public import Erdos1160.FittingCentralizer
public import Mathlib.GroupTheory.GroupAction.ConjAct

import Erdos1160.NormalOddCore

/-!
# Conjugation on the normal odd subgroup
-/

@[expose] public section

namespace Erdos1160

/-- In a finite solvable group without a normal binary subgroup, the largest normal odd
subgroup contains its centralizer. -/
theorem centralizer_le_largest_normal_odd_subgroup
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G) [H.Normal]
    (hmax : ∀ D : Subgroup G, D.Normal → Odd (Nat.card D) → D ≤ H)
    (hcore : ∀ D : Subgroup G, D.Normal → IsPGroup 2 D → D = ⊥) :
    Subgroup.centralizer (H : Set G) ≤ H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply centralizer_le_of_normal_nilpotent_le H
  intro D hD hnil
  apply hmax D hD
  let P : Sylow 2 D := default
  let : (P : Subgroup D).Characteristic := P.characteristic_of_normal inferInstance
  have hmap := hcore ((P : Subgroup D).map D.subtype) inferInstance (P.isPGroup'.map D.subtype)
  have hPbot : (P : Subgroup D) = ⊥ := by
    apply Subgroup.map_subtype_inj.mp
    rw [hmap, Subgroup.map_bot]
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun h => P.ne_bot_of_dvd_card h hPbot

/-- If a finite solvable group has trivial normal binary subgroups, the
conjugation action on its largest normal odd subgroup is faithful on every
binary subgroup. -/
theorem exists_normal_odd_subgroup_faithful_binary_conjugation
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hcore : ∀ D : Subgroup G, D.Normal → IsPGroup 2 D → D = ⊥) :
    ∃ H : Subgroup G, ∃ _ : H.Normal, Odd (Nat.card H) ∧
      ∀ P : Subgroup G, IsPGroup 2 P →
        Function.Injective ((MulAut.conjNormal (H := H)).comp P.subtype) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH, hodd, hmax⟩ := exists_largest_normal_odd_subgroup (Q := G)
  have hc := centralizer_le_largest_normal_odd_subgroup H hmax hcore
  refine ⟨H, hH, hodd, fun P hP => ?_⟩
  have hdisj : Disjoint P H := Subgroup.disjoint_of_coprime_natCard (by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP
    rw [ha]
    exact (Nat.coprime_two_left.mpr hodd).pow_left a)
  apply (MonoidHom.ker_eq_bot_iff ((MulAut.conjNormal (H := H)).comp P.subtype)).mp
  apply le_bot_iff.mp
  intro g hg
  have hconj := MonoidHom.mem_ker.mp hg
  change MulAut.conjNormal (H := H) (g : G) = 1 at hconj
  have hgC : (g : G) ∈ Subgroup.centralizer (H : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hfixed := congrArg Subtype.val (DFunLike.congr_fun hconj (⟨y, hy⟩ : H))
    change ↑(MulAut.conjNormal (H := H) (g : G) (⟨y, hy⟩ : H)) = y at hfixed
    rw [MulAut.conjNormal_apply] at hfixed
    exact (mul_inv_eq_iff_eq_mul.mp hfixed).symm
  have hgH : (g : G) ∈ P ⊓ H := ⟨g.property, hc hgC⟩
  rw [hdisj.eq_bot, Subgroup.mem_bot] at hgH
  exact Subgroup.mem_bot.mpr (Subtype.ext hgH)

end Erdos1160

/-- info: 'Erdos1160.exists_normal_odd_subgroup_faithful_binary_conjugation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_subgroup_faithful_binary_conjugation
