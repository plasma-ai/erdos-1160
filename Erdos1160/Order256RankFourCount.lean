module

public import Erdos1160.Order256RankFourCertificateCount
public import Erdos1160.Order512RankFourRepresentativePivots

@[expose] public section

namespace Erdos1160

/-- The checked rank-four order-64 certificates bound the rank-four order-256 groups. -/
theorem order256_rank_four_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 256 ≤ 433061888 :=
  order256_rank_four_le_of_root_certificates rankFour64RepresentativePivots_checked

end Erdos1160

/-- info: 'Erdos1160.order256_rank_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_four_le
