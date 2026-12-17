module

public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderSixtyFourRankFourRootIsomData
public import Erdos1160.OrderSixtyFourRankThreeRootIsomData

import Mathlib.Algebra.BigOperators.Fin

/-!
# The numerical weights of the selected order-sixty-four roots

These sums use the free counts of the order-128 pivot certificates at
the recorded representative indices.
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The rank-three selection with three steps of rank-three growth. -/
theorem order64_rank_three_representative_weight_sum :
    (∑ j : Fin 137, 2 ^ (3 *
      (order128Certificate order64RankThreeRepresentativeIndices[j.val]!).freeCount + 9)) =
      114894569472 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The rank-four selection with three steps of rank-four growth. -/
theorem order64_rank_four_representative_weight_sum :
    (∑ j : Fin 68, 2 ^ (3 *
      (order128Certificate order64RankFourRepresentativeIndices[j.val]!).freeCount + 12)) =
      125413045043200 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The same rank-four representatives with the smaller exponent offset. -/
theorem order64_rank_four_representative_weight_sum_offset_six :
    (∑ j : Fin 68, 2 ^ (3 *
      (order128Certificate order64RankFourRepresentativeIndices[j.val]!).freeCount + 6)) =
      1959578828800 := by
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order64_rank_three_representative_weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_rank_three_representative_weight_sum

/-- info: 'Erdos1160.order64_rank_four_representative_weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_rank_four_representative_weight_sum

/-- info: 'Erdos1160.order64_rank_four_representative_weight_sum_offset_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_rank_four_representative_weight_sum_offset_six
