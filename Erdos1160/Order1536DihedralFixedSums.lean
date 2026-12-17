module

public import Erdos1160.Order1536DihedralFourFixed
public import Erdos1160.Order1536DihedralSixteenFixed
public import Erdos1160.Order1536FixedFreeComparison
public import Erdos1160.Order1536RankFourSixteenFixedCount
public import Erdos1160.Order1536RankFiveSixteenFixedDihedral

@[expose] public section

namespace Erdos1160

/-- The remaining mixed dihedral sum uses only the rank-three order-256
allowance as an input. -/
theorem order1536_dihedral_four_and_sixteen_fixed_le
    (h₃ : gWith (fun N => Group.rank N = 3) 256 ≤ 7327744) :
    gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 80969077585920 :=
  Nat.add_le_add (order1536_dihedral_four_fixed_le h₃ order256_rank_four_le)
    (order1536_dihedral_sixteen_fixed_le_of_middle_rank_bounds _ _ h₃
      gWith_order1536_sixteen_fixed_rank_four_le gWith_order1536_dihedral_rank_five_sixteen_fixed_le)

/-- The two mixed quotient families and the high-rank cases have fixed
bounds. Only four low-rank kernel counts remain. -/
theorem order1536_le_two_pow49_of_remaining_kernel_ranks
    (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ 2 ^ 40)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ 2 ^ 43)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ 2 ^ 42)
    (h₃' : gWith (fun N => Group.rank N = 3) 256 ≤ 7327744) :
    g 1536 ≤ 2 ^ 49 :=
  (order1536_le_of_specific_kernel_and_fixed_rotation_bounds _ _ _ _
    h₃ h₄ h₅ (order1536_dihedral_four_and_sixteen_fixed_le h₃')).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49_of_remaining_kernel_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49_of_remaining_kernel_ranks
