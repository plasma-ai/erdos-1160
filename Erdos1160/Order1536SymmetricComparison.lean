module

public import Erdos1160.Order1536KernelComparison
public import Erdos1160.Order1536SymmetricFourSharp

@[expose] public section

namespace Erdos1160

/-- With the symmetric quotient family counted, the two remaining
allowances are for low-rank kernels and dihedral quotients. -/
theorem order1536_le_two_pow49_of_low_kernel_and_dihedral_bounds
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ 10750000000000)
    (hD : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 2 ^ 46) :
    g 1536 ≤ 2 ^ 49 :=
  (order1536_le_add_low_kernel_and_mixed_quotient_bounds _ _ _ hA
    gWith_order1536_symmetric_four_le_sharp hD).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49_of_low_kernel_and_dihedral_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49_of_low_kernel_and_dihedral_bounds
