module

public import Erdos1160.Order512RankFourMixedCertificateCount
public import Erdos1160.RankFourFrattiniSquareWords
public import Erdos1160.RankFourGrowthCertificate
public import Erdos1160.RankFourGrowthData

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
/-- The additional rows and group equations are checked on every representative. -/
theorem rank_four_growth_certificates_checked (j : Fin 68)
    (hr : (rankFour64Representative j).rank = 4) :
    (rankFourGrowthData j).Checked (rankFour64Representative j) hr (rankFourFrattiniSquareWords j) := by
  revert hr
  fin_cases j <;> decide +kernel

end Erdos1160
