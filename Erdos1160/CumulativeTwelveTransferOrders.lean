module

public import Erdos1160.FiniteChiefQuotientBounds
public import Erdos1160.CumulativeTwelveTransferSolvability
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Chief-factor counts at seven Sylow transfer orders
-/

public section

open Finset

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem transferOrders_values :
    [2600, 2625, 2660, 2772, 2835, 3220, 3564].map (solvableChiefCountTable refinedChiefActionCount 12) =
      [880434925, 8439046716, 10663658, 28900078, 19291013394, 17186378, 110696511734] := by
  decide +kernel

/-- The seven transfer orders contribute at most 139,363,756,883 groups up to isomorphism. -/
theorem cumulative_twelve_transfer_subtotal_le :
    ∑ n ∈ cumulativeTwelveTransferOrders, g n ≤ 139363756883 := by
  calc
    _ ≤ ∑ n ∈ cumulativeTwelveTransferOrders, solvableChiefCountTable refinedChiefActionCount 12 n := by
      apply sum_le_sum
      intro n hn
      have hbounds : ∀ m ∈ cumulativeTwelveTransferOrders, 0 < m ∧ m ≤ 2 ^ 12 := by decide +kernel
      obtain ⟨hlo, hhi⟩ := hbounds n hn
      exact (g_le_solvable_classes_of_cover (isSolvable_of_mem_cumulativeTwelveTransferOrders hn)).trans
        (gWith_solvable_le_chief_count_table refinedChiefActionCount
          gWith_solvable_le_sum_refined_chief_factors 12 n hlo hhi)
    _ = _ := by
      rw [cumulativeTwelveTransferOrders, List.sum_toFinset _ (by decide : [2600, 2625, 2660, 2772, 2835, 3220, 3564].Nodup), transferOrders_values]
      decide +kernel

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_transfer_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_transfer_subtotal_le
