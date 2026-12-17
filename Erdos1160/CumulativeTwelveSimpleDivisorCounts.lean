module

public import Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.Order2112Count
import Erdos1160.Order2240Count
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Counts at nine orders with solvable simple divisors

Seven orders use the refined chief-factor recurrence directly. Orders 2112
and 2240 use sharper bounds at their proper chief-factor quotients.
-/

public section

open Finset

namespace Erdos1160

private def directOrders : List ℕ := [2208, 2376, 2904, 2912, 3312, 3640, 3920]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem directOrders_values :
    directOrders.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [195718985364, 2095266112, 184220523, 1344638579420, 4809865769, 547134318, 698794402543] := by
  decide +kernel

private theorem directOrders_sum_le : ∑ n ∈ directOrders.toFinset, g n ≤ 2246788454049 := by
  calc
    _ ≤ ∑ n ∈ directOrders.toFinset, solvableChiefCountTable refinedChiefActionCount 12 n := by
      apply sum_le_sum
      intro n hn
      have hsub : directOrders.toFinset ⊆ cumulativeTwelveSimpleDivisorOrders := by decide +kernel
      have hb : ∀ i ∈ directOrders.toFinset, 0 < i ∧ i ≤ 2 ^ 12 := by decide +kernel
      have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G :=
        isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder (hsub hn) G (by rw [hG])
      exact (g_le_solvable_classes_of_cover hsolv).trans
        (gWith_solvable_le_chief_count_table refinedChiefActionCount
          gWith_solvable_le_sum_refined_chief_factors 12 n (hb n hn).1 (hb n hn).2)
    _ = _ := by
      rw [List.sum_toFinset _ (by decide : directOrders.Nodup), directOrders_values]
      decide +kernel

/-- The nine orders together contribute at most 7,637,664,068,979 isomorphism classes. -/
theorem cumulative_twelve_simple_divisor_subtotal_le :
    ∑ n ∈ cumulativeTwelveSimpleDivisorOrders, g n ≤ 7637664068979 := by
  have hsplit : cumulativeTwelveSimpleDivisorOrders = directOrders.toFinset ∪ {2112, 2240} := by decide +kernel
  have hdisj : Disjoint directOrders.toFinset ({2112, 2240} : Finset ℕ) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    decide +kernel
  rw [hsplit, sum_union hdisj]
  have hpair : ∑ n ∈ ({2112, 2240} : Finset ℕ), g n ≤ 5390875614930 := by
    simpa using Nat.add_le_add g_order2112_le g_order2240_le
  exact (Nat.add_le_add directOrders_sum_le hpair).trans_eq (by decide)

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_simple_divisor_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_simple_divisor_subtotal_le
