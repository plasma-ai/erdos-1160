module

public import Erdos1160.JointFiniteSeedAfter3456

import all Erdos1160.CumulativeTwelveFullIndexCounts
import all Erdos1160.CumulativeTwelveNormalPrimePower
import all Erdos1160.JointFiniteSeedAfter3456
import Erdos1160.Order3584Count

/-!
# The two-rank finite seed after the exponent-twelve count batches
-/

public section

open Finset

namespace Erdos1160

private noncomputable def countedTwelveOrders : Finset ℕ :=
  insert 3584 (cumulativeTwelveFullIndexOrders ∪ finiteSeedTwelveNormalPrimePowerOrders)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem fullIndex_disjoint_normalPrimePower :
    Disjoint cumulativeTwelveFullIndexOrders finiteSeedTwelveNormalPrimePowerOrders := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem order3456_notMem_countedTwelveOrders :
    3456 ∉ countedTwelveOrders := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem order3584_notMem_twelveCountUnion :
    3584 ∉ cumulativeTwelveFullIndexOrders ∪ finiteSeedTwelveNormalPrimePowerOrders := by
  decide +kernel

private theorem countedTwelveOrders_subset :
    countedTwelveOrders ⊆ finiteSeedTwelveAfter3456Orders := by
  intro n hn
  refine mem_erase.mpr ⟨fun he => order3456_notMem_countedTwelveOrders (he ▸ hn), ?_⟩
  change n ∈ insert 3584 (cumulativeTwelveFullIndexOrders ∪ finiteSeedTwelveNormalPrimePowerOrders) at hn
  rcases mem_insert.mp hn with rfl | hn
  · exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · rcases mem_union.mp hn with hn | hn
    · exact fullIndexOrders_subset hn
    · exact finiteSeedTwelveNormalPrimePowerOrders_subset hn

private theorem countedTwelveOrders_sum_le :
    ∑ n ∈ countedTwelveOrders, g n ≤ 6521895038414441829 := by
  rw [countedTwelveOrders, sum_insert order3584_notMem_twelveCountUnion,
    sum_union fullIndex_disjoint_normalPrimePower]
  exact (Nat.add_le_add order3584_count_le
    (Nat.add_le_add cumulative_twelve_full_index_subtotal_le
      sum_g_finiteSeedTwelveNormalPrimePowerOrders_le)).trans_eq (by decide +kernel)

/-- The exponent-twelve orders remaining after the order-3456, order-3584,
full-index Sylow and normal prime-power Sylow counts. -/
noncomputable def finiteSeedTwelveRemainingOrders : Finset ℕ :=
  finiteSeedTwelveAfter3456Orders \ countedTwelveOrders

/-- The four count batches narrow the exponent-twelve subtotal for the two-rank finite seed. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_combined_counts
    (h12 : ∑ n ∈ finiteSeedTwelveRemainingOrders, g n ≤ 274862757101482094465)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 := by
  refine finiteCumulative_thirteen_of_two_higman_ranks_and_order3456 ?_ h1024
  rw [← sum_sdiff countedTwelveOrders_subset, ← finiteSeedTwelveRemainingOrders]
  exact (Nat.add_le_add h12 countedTwelveOrders_sum_le).trans_eq (by decide +kernel)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_combined_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_combined_counts
