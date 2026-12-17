module

public import Erdos1160.Order1536DihedralFixedSums
public import Erdos1160.Order512RankFiveBudget
public import Erdos1160.Order512RankThreeVerifiedCount
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- The mixed Sylow families are counted once the verified rank-three
kernel certificate is included. -/
theorem order1536_dihedral_four_and_sixteen_fixed_classes_le :
    gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 80969077585920 :=
  order1536_dihedral_four_and_sixteen_fixed_le order256_rank_three_le

/-- The order-1536 allowance requires only the remaining kernel counts at
ranks four and five. -/
theorem order1536_le_two_pow49_of_rank_four_and_five
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ 2 ^ 43)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ 2 ^ 42) :
    g 1536 ≤ 2 ^ 49 := by
  have h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ 2 ^ 40 := by
    refine le_trans (Higman.gWith_le_of_order_cover ?_) (order512_rank_three_le.trans (by decide +kernel))
    intro P _ hP
    exact hP.1
  exact order1536_le_two_pow49_of_remaining_kernel_ranks h₃ h₄ h₅ order256_rank_three_le

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49_of_rank_four_and_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49_of_rank_four_and_five
