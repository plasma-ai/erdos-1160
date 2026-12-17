module

public import Erdos1160.RadicalFreeSocle

import all Erdos1160.PiSimpleCoordinateAction
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Characteristic socles and solvable radicals

The solvable radical is characteristic, so the radical of a normal subgroup
maps to a solvable normal subgroup of the ambient group. Automorphisms also
permute the minimal nontrivial normal subgroups and hence preserve the socle.
-/

@[expose] public section

namespace Erdos1160

/-- Every automorphism preserves the solvable radical. -/
instance solvableRadical_characteristic (G : Type*) [Group G] [Finite G] :
    (solvableRadical G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  let R := solvableRadical G
  let : (R.map e.toMonoidHom).Normal :=
    (MulEquiv.normal_map_iff (f := e)).mpr (solvableRadical_normal G)
  let : Group.IsSolvable (R.map e.toMonoidHom) :=
    Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective R)
  exact le_solvableRadical (R.map e.toMonoidHom)

/-- A normal subgroup of a finite group with trivial solvable radical has
trivial solvable radical. -/
theorem normal_subgroup_no_solvable_normal_subgroup {G : Type*} [Group G] [Finite G]
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    (N : Subgroup G) [N.Normal] :
    ∀ H : Subgroup N, H.Normal → Group.IsSolvable H → H = ⊥ := by
  let R := solvableRadical N
  let : R.Characteristic := solvableRadical_characteristic N
  have hsolv : Group.IsSolvable (R.map N.subtype) :=
    Group.isSolvable_of_surjective (N.subtype.subgroupMap_surjective R)
  have hR : R = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective R N.subtype_injective).mp
      (hrad (R.map N.subtype) inferInstance hsolv)
  intro H hH hsolvH
  exact le_bot_iff.mp ((le_solvableRadical H).trans_eq hR)

/-- Every automorphism preserves the socle. -/
instance socle_characteristic (G : Type*) [Group G] : (socle G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  apply Subgroup.map_le_iff_le_comap.mpr
  change sSup {N : Subgroup G | IsMinimalNormalSubgroup N} ≤ (socle G).comap e.toMonoidHom
  apply sSup_le
  intro N hN
  have hmap : IsMinimalNormalSubgroup (N.map e.toMonoidHom) :=
    (isMinimalNormalSubgroup_map_iff e N).mpr hN
  exact Subgroup.map_le_iff_le_comap.mp (IsMinimalNormalSubgroup.le_socle hmap)

/-- A finite group with no nontrivial proper characteristic subgroup equals
its socle. -/
theorem socle_eq_top_of_no_proper_characteristic (G : Type*) [Group G] [Finite G]
    (hchar : ∀ H : Subgroup G, H.Characteristic → H = ⊥ ∨ H = ⊤) :
    socle G = ⊤ := by
  classical
  by_cases htop : (⊤ : Subgroup G) = ⊥
  · refine le_antisymm le_top ?_
    rw [htop]
    exact bot_le
  obtain ⟨N, -, hN⟩ := exists_minimal_le_of_wellFoundedLT
    (fun H : Subgroup G => H.Normal ∧ H ≠ ⊥) ⊤ ⟨inferInstance, htop⟩
  refine (hchar (socle G) inferInstance).resolve_left ?_
  intro hs
  exact hN.prop.2 (le_bot_iff.mp ((IsMinimalNormalSubgroup.le_socle hN).trans_eq hs))

end Erdos1160

/-- info: 'Erdos1160.normal_subgroup_no_solvable_normal_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_subgroup_no_solvable_normal_subgroup

/-- info: 'Erdos1160.socle_eq_top_of_no_proper_characteristic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.socle_eq_top_of_no_proper_characteristic
