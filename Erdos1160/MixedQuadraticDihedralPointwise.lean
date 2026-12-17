module

public import Erdos1160.MixedQuadraticDihedralBudget
public import Erdos1160.MixedQuadraticDihedralProfile

/-!
# The mixed dihedral central-square comparison
-/

@[expose] public section

namespace Erdos1160

/-- The mixed odd-part-three groups with central elementary squares in the
Sylow two-core use at most one part in 128 of the binary groups outside
the normal cyclic order-four replacement. -/
theorem mixed_quadratic_dihedral_pointwise {n : ℕ} (hn : 13 ≤ n) :
    128 * gWith (fun G => ∃ d, Higman.HasMixedOddThreeCentralSquareCore n d G) (6 * 2 ^ n) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) := by
  rw [mul_comm 6]
  exact (Nat.mul_le_mul_left 128 (Higman.gWith_mixed_odd_three_central_square_core_le_profile_sum n)).trans
    (mixed_quadratic_dihedral_profile_budget hn)

end Erdos1160

/-- info: 'Erdos1160.mixed_quadratic_dihedral_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_quadratic_dihedral_pointwise
