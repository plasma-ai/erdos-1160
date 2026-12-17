module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Fin.VecNotation

/-!
# Generating pairs from cyclic subgroups of index at most two
-/

@[expose] public section

namespace Erdos1160

/-- A finite group with a cyclic subgroup of index at most two is generated
by a pair, allowing a redundant generator when the group is cyclic. -/
theorem exists_generating_pair_of_cyclic_index_le_two
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [IsCyclic H]
    (hindex : H.index ≤ 2) :
    ∃ q : Fin 2 → G, Subgroup.closure (Set.range q) = ⊤ := by
  have hpos := H.index_ne_zero_of_finite
  have hdvd : H.index ∣ 2 := by
    have hi : H.index = 1 ∨ H.index = 2 := by omega
    rcases hi with hi | hi <;> simp [hi]
  obtain ⟨g, hg⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  obtain ⟨a, ha⟩ := H.index_dvd_two_iff.mp hdvd
  let q : Fin 2 → G := ![g, a]
  refine ⟨q, (Subgroup.eq_top_iff' _).2 ?_⟩
  have hle : H ≤ Subgroup.closure (Set.range q) := by
    rw [← hg]
    exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨0, rfl⟩)
  have ha' : a ∈ Subgroup.closure (Set.range q) := Subgroup.subset_closure ⟨1, rfl⟩
  intro b
  rcases ha b with hab | hb
  · simpa using mul_mem (hle hab) (inv_mem ha')
  · exact hle hb

end Erdos1160

/-- info: 'Erdos1160.exists_generating_pair_of_cyclic_index_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_pair_of_cyclic_index_le_two
