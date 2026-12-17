module

public import Erdos1160.Order1536SixteenFixedCyclicFrattini
public import Erdos1160.Order256NoncentralCyclicSixteenFixedCount

/-!
# Sixteen rotation-fixed elements with noncentral rank-six kernels
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- The order-1536 dihedral count with sixteen fixed elements and a
noncentral rank-six kernel. -/
theorem gWith_order1536_sixteen_fixed_noncentral_rank_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      (¬ frattini N ≤ center N) ∧ HasExactFixedDihedralRotation N 16 E) 1536 ≤ 1932735283200 :=
  gWith_order1536_sixteen_fixed_noncentral_rank_six_le_of_kernel_bound (2 ^ 20)
    gWith_order256_rank_six_noncentral_cyclic_sixteen_fixed_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_noncentral_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_noncentral_rank_six_le
