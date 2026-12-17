module

public import Erdos1160.Order512RankFourProjectedCount
public import Erdos1160.Order512RankFourRepresentativePivots
public import Erdos1160.RankFourGrowthCertificateChecks
public import Erdos1160.RankFourGrowthWeightTotal

@[expose] public section

namespace Erdos1160

/-- The marked extension count bounds the rank-four groups of order 512. -/
theorem order512_rank_four_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 512 ≤ 8429074644992 := by
  rw [← rank_four_growth_total_weight]
  exact order512_rank_four_le_projected_sum rankFour64RepresentativePivots_checked
    rank_four_growth_certificates_checked

end Erdos1160

/-- info: 'Erdos1160.order512_rank_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_four_le
