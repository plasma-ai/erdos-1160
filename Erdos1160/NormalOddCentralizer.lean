module

public import Erdos1160.NormalNilpotentPrime
public import Mathlib.GroupTheory.Solvable

/-!
# Self-centralizing normal odd subgroups in solvable groups

When all normal odd subgroups are abelian, a maximal one is self-centralizing
if there is no nontrivial normal 2-subgroup.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance normalOddCentralizerPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A solvable finite group with no nontrivial normal 2-subgroup has a
self-centralizing normal odd subgroup when its normal odd subgroups are abelian. -/
theorem exists_normal_odd_selfCentralizing_of_solvable [Group.IsSolvable G]
    (hcore : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥)
    (hcomm : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → IsMulCommutative N) :
    ∃ H : Subgroup G, H.Normal ∧ Odd (Nat.card H) ∧ Subgroup.centralizer (H : Set G) = H := by
  classical
  obtain ⟨H, hH⟩ := exists_maximal_of_wellFoundedGT
    (fun N : Subgroup G => N.Normal ∧ Odd (Nat.card N))
    ⟨⊥, inferInstance, by simp⟩
  let : H.Normal := hH.prop.1
  let : IsMulCommutative H := hcomm H hH.prop.1 hH.prop.2
  let C := Subgroup.centralizer (H : Set G)
  have hHC : H ≤ C := Subgroup.le_centralizer H
  refine ⟨H, hH.prop.1, hH.prop.2, le_antisymm ?_ hHC⟩
  by_contra hCH
  let π := QuotientGroup.mk' H
  have hCmap : (C.map π).Normal := (inferInstance : C.Normal).map π
    (QuotientGroup.mk'_surjective H)
  have hCmap_ne : C.map π ≠ ⊥ := by
    intro hc
    have hle := (Subgroup.map_eq_bot_iff C).mp hc
    exact hCH (by simpa [π] using hle)
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Subgroup (G ⧸ H) => N.Normal ∧ N ≠ ⊥ ∧ N ≤ C.map π)
    ⟨C.map π, hCmap, hCmap_ne, le_rfl⟩
  let : S.Normal := hS.prop.1
  have hSab : IsMulCommutative S := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    by_contra hn
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hS.prop.2.1
    exact hlt.not_ge (hS.le_of_le ⟨Subgroup.commutator_normal S S, hn,
      hlt.le.trans hS.prop.2.2⟩ hlt.le)
  let R := S.comap π
  let : R.Normal := Subgroup.normal_comap π
  have hHR : H ≤ R := QuotientGroup.le_comap_mk' H S
  have hRC : R ≤ C := calc
    R ≤ (C.map π).comap π := Subgroup.comap_mono hS.prop.2.2
    _ = C := by simp [π, sup_of_le_right hHC]
  let f : R →* S := (π.comp R.subtype).codRestrict S fun x => x.property
  let : IsMulCommutative S := hSab
  let : Group.IsNilpotent R := Subgroup.isNilpotent_of_ker_le_center f (by
    intro x hx
    have hπx : π (x : G) = 1 := congrArg Subtype.val hx
    have hxH : (x : G) ∈ H := by simpa [π] using hπx
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (hRC y.property (x : G) hxH).symm)
  have hRodd : Odd (Nat.card R) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot R hcore
  have hRH : R ≤ H := hH.2 ⟨inferInstance, hRodd⟩ hHR
  have hRmap : R.map π = S := Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective H) S
  have hmap_bot : R.map π = ⊥ := (Subgroup.map_eq_bot_iff R).mpr (by simpa [π] using hRH)
  exact hS.prop.2.1 (hRmap.symm.trans hmap_bot)

end Erdos1160

/-- info: 'Erdos1160.exists_normal_odd_selfCentralizing_of_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_selfCentralizing_of_solvable
