module

public import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace Erdos1160

/-- A normal p-subgroup containing every normal p-subgroup is characteristic. -/
theorem characteristic_of_contains_normal_p_subgroups {G : Type*} [Group G] {p : ℕ}
    (N : Subgroup G) [N.Normal] (hN : IsPGroup p N)
    (hmax : ∀ H : Subgroup G, H.Normal → IsPGroup p H → H ≤ N) : N.Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  exact hmax (N.map e.toMonoidHom) ((inferInstance : N.Normal).map _ e.surjective)
    (hN.map _)

/-- The largest normal p-subgroup is the core of any Sylow p-subgroup. -/
theorem sylow_normalCore_characteristic {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : P.normalCore.Characteristic :=
  characteristic_of_contains_normal_p_subgroups P.normalCore (P.isPGroup'.to_le P.normalCore_le)
    (fun H hH hp => by
      let : H.Normal := hH
      exact Subgroup.normal_le_normalCore.mpr (hp.le_sylow_of_normal P))

/-- A normal subgroup of a group with trivial normal p-core also has
trivial normal p-core. -/
theorem no_normal_p_subgroup_of_normal_subgroup {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal]
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup p N → N = ⊥)
    (H : Subgroup K) [H.Normal] (hH : IsPGroup p H) : H = ⊥ := by
  let P : Sylow p K := Classical.choice inferInstance
  let : P.normalCore.Characteristic := sylow_normalCore_characteristic P
  have hmap : P.normalCore.map K.subtype = ⊥ :=
    hcore _ inferInstance ((P.isPGroup'.to_le P.normalCore_le).map K.subtype)
  have hbot : P.normalCore = ⊥ :=
    Subgroup.map_injective K.subtype_injective (hmap.trans (Subgroup.map_bot K.subtype).symm)
  exact le_bot_iff.mp (hbot ▸ (Subgroup.normal_le_normalCore.mpr (hH.le_sylow_of_normal P) :
    H ≤ P.normalCore))

/-- A surjection with p-group kernel onto a group with trivial normal p-core
has characteristic kernel. -/
theorem characteristic_ker_of_no_normal_p_subgroup {G Q : Type*} [Group G] [Group Q] {p : ℕ}
    (f : G →* Q) (hf : Function.Surjective f) (hker : IsPGroup p f.ker)
    (hcore : ∀ H : Subgroup Q, H.Normal → IsPGroup p H → H = ⊥) :
    f.ker.Characteristic := by
  apply characteristic_of_contains_normal_p_subgroups f.ker hker
  intro H hH hp
  exact (Subgroup.map_eq_bot_iff H).mp (hcore (H.map f) (hH.map _ hf) (hp.map f))

end Erdos1160

/-- info: 'Erdos1160.characteristic_ker_of_no_normal_p_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.characteristic_ker_of_no_normal_p_subgroup
