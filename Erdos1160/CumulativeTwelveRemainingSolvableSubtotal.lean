module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable

import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Solvable classes at the 36 remaining exponent-twelve orders

Evaluate the refined chief-factor recurrence in six blocks.
-/

public section

open Finset

namespace Erdos1160

private def orders2080To2268 : List ℕ := [2080, 2100, 2160, 2184, 2200, 2268]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders2080To2268_values :
    orders2080To2268.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [905674224786, 332197800, 2709145492592,
        27015588, 603397063, 95154519138] := by
  decide +kernel

private def orders2352To2700 : List ℕ := [2352, 2400, 2448, 2464, 2520, 2700]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders2352To2700_values :
    orders2352To2700.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [49162977043, 225559200909027, 3513210137,
        968728375146, 2874548454, 30343931459] := by
  decide +kernel

private def orders2800To3000 : List ℕ := [2800, 2808, 2880, 2940, 2976, 3000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders2800To3000_values :
    orders2800To3000.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [270064312619, 2241633840, 8385678064219214161,
        730928606, 290910104564, 1925953743722] := by
  decide +kernel

private def orders3024To3360 : List ℕ := [3024, 3120, 3168, 3240, 3300, 3360]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders3024To3360_values :
    orders3024To3360.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [2974796508832, 24814880638, 31908506359761,
        33100243652752, 759172052, 131787905059324] := by
  decide +kernel

private def orders3420To3648 : List ℕ := [3420, 3432, 3444, 3528, 3600, 3648]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders3420To3648_values :
    orders3420To3648.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [50316346, 40234200, 1206320,
        13038959544, 9266378411390, 39808353741575908] := by
  decide +kernel

private def orders3696To4080 : List ℕ := [3696, 3744, 3780, 3960, 4032, 4080]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orders3696To4080_values :
    orders3696To4080.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [25897585510, 36078450960353, 16003902466,
        4694837310, 9703702847914527625, 40814674594] := by
  decide +kernel

private def remainingOrders : List ℕ :=
  orders2080To2268 ++ orders2352To2700 ++ orders2800To3000 ++
    orders3024To3360 ++ orders3420To3648 ++ orders3696To4080

/-- The 36 orders in the solvable-class subtotal. -/
def cumulativeTwelveRemainingOrderTable : Finset ℕ := remainingOrders.toFinset

private theorem remainingOrders_bounds : ∀ n ∈ cumulativeTwelveRemainingOrderTable,
    0 < n ∧ n ≤ 2 ^ 12 := by
  decide +kernel

private theorem remainingOrders_nodup : remainingOrders.Nodup := by
  decide +kernel

private theorem remainingSolvableCountTable_sum :
    (∑ n ∈ cumulativeTwelveRemainingOrderTable,
      solvableChiefCountTable refinedChiefActionCount 12 n) = 18129667322933560670 := by
  rw [cumulativeTwelveRemainingOrderTable, List.sum_toFinset _ remainingOrders_nodup]
  unfold remainingOrders
  simp only [List.map_append,
    orders2080To2268_values, orders2352To2700_values, orders2800To3000_values,
    orders3024To3360_values, orders3420To3648_values, orders3696To4080_values]
  decide +kernel

/-- The solvable classes at the 36 remaining orders contribute at most
18,129,667,322,933,560,670 classes. -/
theorem cumulative_twelve_remaining_order_table_solvable_subtotal_le :
    (∑ n ∈ cumulativeTwelveRemainingOrderTable, gWith (fun E => Group.IsSolvable E) n) ≤
      18129667322933560670 := by
  calc
    _ ≤ ∑ n ∈ cumulativeTwelveRemainingOrderTable,
        solvableChiefCountTable refinedChiefActionCount 12 n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hlo, hhi⟩ := remainingOrders_bounds n hn
      exact gWith_solvable_le_chief_count_table refinedChiefActionCount
        gWith_solvable_le_sum_refined_chief_factors 12 n hlo hhi
    _ = _ := remainingSolvableCountTable_sum

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_remaining_order_table_solvable_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_remaining_order_table_solvable_subtotal_le
