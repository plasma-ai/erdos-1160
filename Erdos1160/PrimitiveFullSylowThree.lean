module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Primitive groups containing a full Sylow three subgroup
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1160

/-- Every Sylow three subgroup of the permutation group on at least three
points contains a three-cycle. -/
theorem exists_threeCycle_mem_sylow_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 3 ≤ Fintype.card α) (P : Sylow 3 (Perm α)) :
    ∃ g : Perm α, g ∈ (P : Subgroup (Perm α)) ∧ g.IsThreeCycle := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e := Fintype.equivFin α
  let a := e.symm ⟨0, by omega⟩
  let b := e.symm ⟨1, by omega⟩
  let c := e.symm ⟨2, by omega⟩
  have hab : a ≠ b := fun h => by
    have he := e.symm.injective h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  have hac : a ≠ c := fun h => by
    have he := e.symm.injective h
    exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
  have hbc : b ≠ c := fun h => by
    have he := e.symm.injective h
    exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he)
  let s := Equiv.swap a b * Equiv.swap a c
  have hs : s.IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  have hz : IsPGroup 3 (Subgroup.zpowers s) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hs.orderOf, pow_one])
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (Perm α) Q P
  refine ⟨MulAut.conj u s, ?_, ?_⟩
  · have hmem : s ∈ (Q : Subgroup (Perm α)) := hQ (Subgroup.mem_zpowers _)
    change MulAut.conj u s ∈ (P : Set (Perm α))
    rw [← hu, Sylow.coe_smul]
    exact Set.smul_mem_smul_set hmem
  · have hconj : IsConj s (MulAut.conj u s) := isConj_iff.mpr ⟨u, rfl⟩
    change (MulAut.conj u s).cycleType = {3}
    exact (Perm.isConj_iff_cycleType_eq.mp hconj).symm.trans hs.cycleType

/-- A primitive permutation group containing an ambient Sylow three
subgroup contains the alternating group. -/
theorem alternatingGroup_le_of_isPreprimitive_of_sylow_three_le
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 3 ≤ Fintype.card α)
    (H : Subgroup (Perm α)) (hH : IsPreprimitive H α)
    (P : Sylow 3 (Perm α)) (hP : (P : Subgroup (Perm α)) ≤ H) :
    alternatingGroup α ≤ H := by
  obtain ⟨g, hg, hcycle⟩ := exists_threeCycle_mem_sylow_three hα P
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hH hcycle (hP hg)

end Erdos1160

/-- info: 'Erdos1160.alternatingGroup_le_of_isPreprimitive_of_sylow_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.alternatingGroup_le_of_isPreprimitive_of_sylow_three_le
