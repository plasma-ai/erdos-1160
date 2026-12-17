module

public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace Erdos1160

/-- The last nontrivial derived subgroup of a nontrivial solvable group is normal and abelian. -/
theorem exists_nontrivial_normal_abelian {G : Type*} [Group G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  induction n with
  | zero => exact (top_ne_bot hn).elim
  | succ n ih =>
    by_cases hA : derivedSeries G n = ⊥
    · exact ih hA
    · exact ⟨derivedSeries G n, derivedSeries_normal G n, hA,
        Subgroup.commutator_self_eq_bot_iff.mp hn⟩

end Erdos1160

/-- info: 'Erdos1160.exists_nontrivial_normal_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nontrivial_normal_abelian
