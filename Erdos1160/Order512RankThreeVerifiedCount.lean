module

public import Erdos1160.Order256RankThreeCertificateCount
public import Erdos1160.OrderSixtyFourRankThreeRepresentativePivots
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckComplete

/-!
# Verified counts of rank-three groups of orders 256 and 512
-/

@[expose] public section

namespace Erdos1160

/-- At most 7,327,744 groups of order 256 have generator rank three. -/
theorem order256_rank_three_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 256 ≤ 7327744 :=
  order256_rank_three_le_of_root_certificates order64RankThreeRootIsochecked_or_same
    rankThree64PivotCertificates_checked

/-- At most 114,894,569,472 groups of order 512 have generator rank three. -/
theorem order512_rank_three_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 512 ≤ 114894569472 :=
  order512_rank_three_le_of_root_certificates order64RankThreeRootIsochecked_or_same
    rankThree64PivotCertificates_checked

end Erdos1160

/-- info: 'Erdos1160.order256_rank_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_three_le

/-- info: 'Erdos1160.order512_rank_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_three_le
