module

public import Erdos1160.RankFourChildKeyAggregation
public import Erdos1160.RankFourChildKeySemantics
public import Erdos1160.RankFourChildCheckedWeights

/-!
# The order-1024 rank-four count from the child obstruction certificate
-/

@[expose] public section

namespace Erdos1160.RankFourChildKeys

/-- The actual 68-root count with its checked weighted total. -/
theorem order1024_rank_four_le_of_child_dimension_certificate (h : ChildDimensionCertificate) :
    gWith (fun G => Group.rank G = 4) 1024 ≤ 71603384066506752 := by
  have bound := order1024_rank_four_le_packed_child_total h
  simpa only [totalWeight_eq_rootWeight, sum_rootWeight] using bound

end Erdos1160.RankFourChildKeys
