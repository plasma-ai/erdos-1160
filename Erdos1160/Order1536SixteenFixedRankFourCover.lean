module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.RestrictedKernelCount

/-!
# Aggregating the sixteen-fixed dihedral classes in kernel rank four

The per-kernel allowance sums over the rank-four isomorphism classes
because the number of rotation fixed points is invariant under a change
of kernel coordinates.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A dihedral extension with a rank-four kernel of order 256 and exactly
sixteen fixed points under the lifted rotation. -/
def HasRankFourKernel256SixteenFixedRotation (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 4 ∧
    HasExactFixedDihedralRotation N 16 G

/-- A bound on the rank-four kernel classes and a uniform fibre bound give
the corresponding order-1536 class count. -/
theorem gWith_order1536_sixteen_fixed_rank_four_le_of_bounds
    (hKernel : gWith (fun N => Group.rank N = 4) 256 ≤ 433061888)
    (hFiber : ∀ N : FiniteGrp.{0}, Nat.card N = 256 → Group.rank N = 4 →
      gWith (HasExactFixedDihedralRotation N 16) 1536 ≤ 49152) :
    gWith HasRankFourKernel256SixteenFixedRotation 1536 ≤ 21285857918976 := by
  have hCount := gWith_by_restricted_kernel_le (fun N => Group.rank N = 4)
    (fun N G => HasExactFixedDihedralRotation N 16 G) 256 1536 49152
    (fun N N' G e h => hasExactFixedDihedralRotation_changeKernel N N' G e h) hFiber
  exact hCount.trans (Nat.mul_le_mul_right _ hKernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_rank_four_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_rank_four_le_of_bounds
