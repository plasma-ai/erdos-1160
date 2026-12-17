module

public import Erdos1160.CyclicIndexTwo
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Generators of subgroups of the units modulo nine and fifteen

The units modulo nine form a cyclic group. The powers of two form
an index-two cyclic subgroup of the units modulo fifteen.
-/

@[expose] public section

namespace Erdos1160

/-- Every subgroup of the units modulo nine is cyclic. -/
theorem isCyclic_subgroup_zmodUnits_nine (T : Subgroup (ZMod 9)ˣ) : IsCyclic T := by
  let : IsCyclic (ZMod 9)ˣ := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) 2
  exact isCyclic_of_injective T.subtype T.subtype_injective

/-- Every subgroup of the units modulo nine has a generating pair. -/
theorem exists_generating_pair_subgroup_zmodUnits_nine (T : Subgroup (ZMod 9)ˣ) :
    ∃ q : Fin 2 → T, Subgroup.closure (Set.range q) = ⊤ := by
  let : IsCyclic T := isCyclic_subgroup_zmodUnits_nine T
  apply exists_generating_pair_of_cyclic_index_le_two (⊤ : Subgroup T)
  simp

private theorem orderOf_two_unit_fifteen :
    orderOf (ZMod.unitOfCoprime (n := 15) 2 (by decide)) = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x := ZMod.unitOfCoprime (n := 15) 2 (by decide)
  change orderOf x = 4
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · intro hx
    have hx' : (2 : ZMod 15) ^ 2 = 1 := congrArg Units.val hx
    exact (by decide : (2 : ZMod 15) ^ 2 ≠ 1) hx'
  · exact Units.ext (by decide : (2 : ZMod 15) ^ 4 = 1)

/-- Every subgroup of the units modulo fifteen has a cyclic subgroup
of index at most two. -/
theorem exists_cyclic_index_le_two_subgroup_zmodUnits_fifteen
    (T : Subgroup (ZMod 15)ˣ) :
    ∃ K : Subgroup T, IsCyclic K ∧ K.index ≤ 2 := by
  let x := ZMod.unitOfCoprime (n := 15) 2 (by decide)
  let D := Subgroup.zpowers x
  have hD : Nat.card D = 4 := (Nat.card_zpowers x).trans orderOf_two_unit_fifteen
  have hU : Nat.card (ZMod 15)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hindex : D.index = 2 := by
    have h := D.index_mul_card
    rw [hD, hU] at h
    omega
  let K := D.comap T.subtype
  have hK : IsCyclic K :=
    isCyclic_of_injective (T.subtype.subgroupComap D)
      (T.subtype.subgroupComap_injective D T.subtype_injective)
  refine ⟨K, hK, ?_⟩
  have hindexTop : D.relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right, hindex]
  calc
    K.index = D.relIndex T.subtype.range := D.index_comap T.subtype
    _ ≤ D.relIndex ⊤ :=
      Subgroup.relIndex_le_of_le_right le_top (by rw [hindexTop]; decide)
    _ = 2 := hindexTop

/-- Every subgroup of the units modulo fifteen has a generating pair. -/
theorem exists_generating_pair_subgroup_zmodUnits_fifteen (T : Subgroup (ZMod 15)ˣ) :
    ∃ q : Fin 2 → T, Subgroup.closure (Set.range q) = ⊤ := by
  obtain ⟨K, hK, hindex⟩ := exists_cyclic_index_le_two_subgroup_zmodUnits_fifteen T
  exact exists_generating_pair_of_cyclic_index_le_two K hindex

end Erdos1160

/-- info: 'Erdos1160.exists_generating_pair_subgroup_zmodUnits_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_pair_subgroup_zmodUnits_nine

/-- info: 'Erdos1160.exists_generating_pair_subgroup_zmodUnits_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_pair_subgroup_zmodUnits_fifteen
