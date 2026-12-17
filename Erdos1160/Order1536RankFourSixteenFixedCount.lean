module

public import Erdos1160.Order1536RankFourSixteenFixedInverters
public import Erdos1160.Order1536SixteenFixedRankFourCover
public import Erdos1160.Order256RankFourCount

/-!
# The rank-four sixteen-fixed dihedral count at order 1536
-/

@[expose] public section

namespace Erdos1160

/-- The verified kernel and extension counts bound the rank-four branch
with sixteen rotation-fixed elements. -/
theorem gWith_order1536_sixteen_fixed_rank_four_le :
    gWith HasRankFourKernel256SixteenFixedRotation 1536 ≤ 21285857918976 :=
  gWith_order1536_sixteen_fixed_rank_four_le_of_bounds order256_rank_four_le
    gWith_order1536_rank_four_sixteen_fixed_kernel_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_rank_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_rank_four_le
