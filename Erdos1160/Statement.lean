module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Statement of Erdős Problem 1160: group counts below powers of two

The two counts `g` and `gWith` and the normal subgroup condition below agree
with the definitions in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos1160

/-- The group has a normal subgroup of odd order and index at most 1024. -/
def HasOddNormalSubgroupOfSmallIndex (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ N.index ≤ 1024

end Erdos1160
