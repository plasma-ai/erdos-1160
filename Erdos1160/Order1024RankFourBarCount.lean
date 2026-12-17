module

public import Erdos1160.Order1024RankFourPackedChildren
public import Erdos1160.Order3072RankFiveAbelianAllowance
import Erdos1160.ParentBarGeometricChecks
import Erdos1160.ParentBarTermCertificates

/-!
# The rank-four order-1024 count from central extensions of the 68 marked roots
-/

public section

open Finset

namespace Erdos1160

/-- The 68 checked parent packets bound all rank-four groups of order 1024. -/
theorem order1024_rank_four_le_71603384066506752 :
    gWith (fun P : FiniteGrp.{0} => Group.rank P = 4) 1024 ≤ 71603384066506752 :=
  RankFourChildKeys.order1024_rank_four_le_of_child_dimension_certificate
    (CentralChild.actual_child_dimension_of_certified_terms CentralChild.parentBar_rootTermsCertified)

/-- The abelian rank-five residual suffices for the order-3072 estimate. -/
theorem order3072_le_two_pow67_of_abelian_rankFive_count
    (h : gWith Order1024AbelianRankFiveResidual 1024 ≤ 128127992635070341) : g 3072 ≤ 2 ^ 67 :=
  order3072_le_two_pow67_of_rankFive_abelian_residual
    (order1024_abelian_weighted_residual_of_rank_four_bound order1024_rank_four_le_71603384066506752 h)

/-- The 47 remaining orders and the abelian rank-five residual suffice at exponent 13. -/
theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_abelian_rankFive_count
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h : gWith Order1024AbelianRankFiveResidual 1024 ≤ 128127992635070341) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFive_abelian_residual h12
    (order1024_abelian_weighted_residual_of_rank_four_bound order1024_rank_four_le_71603384066506752 h)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_four_le_71603384066506752' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_four_le_71603384066506752

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_abelian_rankFive_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_abelian_rankFive_count
