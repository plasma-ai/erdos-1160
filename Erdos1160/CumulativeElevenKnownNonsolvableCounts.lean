module

public import Erdos1160.CumulativeElevenAfter1080SolvableSplit

import Erdos1160.Order1040Solvable
import Erdos1160.Order1260NonsolvableCount
import Erdos1160.Order1440
import Erdos1160.Order1560
import Erdos1160.Order1620NonsolvableCount
import Erdos1160.Order1680Nonsolvable
import Erdos1160.Order1800Count
import Erdos1160.Order1980Count
import Erdos1160.Order2016Nonsolvable

/-!
# The exponent-eleven comparison after the known nonsolvable counts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The remaining orders after counting the nonsolvable classes at orders
1040, 1260, 1440, 1560, 1620, 1680, 1800, 1980, and 2016. -/
def refinedElevenNonsolvableResidualOrders : Finset ℕ :=
  let after1260 := (((refinedElevenSolvableOrders.erase 1980).erase 1620).erase 1040).erase 1260
  ((((after1260.erase 1800).erase 2016).erase 1560).erase 1680).erase 1440

/-- The remaining nonsolvable count suffices for the total residual count. -/
theorem finiteSeedEleven_sum_le_of_refined_nonsolvable_residual
    (h : ∑ n ∈ refinedElevenNonsolvableResidualOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n ≤ 325309699712492) :
    ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404 := by
  apply finiteSeedEleven_sum_le_of_nonsolvable_after1080_subtotal
  refine (sum_le_sum_of_subset finiteSeedElevenAfter1080Orders_subset_refinedElevenSolvableOrders).trans ?_
  let count := gWith (fun G => ¬ Group.IsSolvable G)
  let after1980 := refinedElevenSolvableOrders.erase 1980
  let after1620 := after1980.erase 1620
  let after1040 := after1620.erase 1040
  let after1260 := after1040.erase 1260
  let after1800 := after1260.erase 1800
  let after2016 := after1800.erase 2016
  let after1560 := after2016.erase 1560
  let after1680 := after1560.erase 1680
  change ∑ n ∈ refinedElevenSolvableOrders, count n ≤ 329323464145644
  have h1980 : 1980 ∈ refinedElevenSolvableOrders := by decide +kernel
  have h1620 : 1620 ∈ after1980 := by decide +kernel
  have h1040 : 1040 ∈ after1620 := by decide +kernel
  have h1260 : 1260 ∈ after1040 := by decide +kernel
  have h1800 : 1800 ∈ after1260 := by decide +kernel
  have h2016 : 2016 ∈ after1800 := by decide +kernel
  have h1560 : 1560 ∈ after2016 := by decide +kernel
  have h1680 : 1680 ∈ after1560 := by decide +kernel
  have h1440 : 1440 ∈ after1680 := by decide +kernel
  have h1800Count : count 1800 ≤ 513352800 := by
    refine (show count 1800 ≤ g 1800 from ?_).trans g_one_thousand_eight_hundred_le
    rw [g_eq_solvable_add_nonsolvable]
    exact Nat.le_add_left _ _
  rw [← sum_erase_add refinedElevenSolvableOrders count h1980,
    ← sum_erase_add after1980 count h1620,
    ← sum_erase_add after1620 count h1040,
    ← sum_erase_add after1040 count h1260,
    ← sum_erase_add after1260 count h1800,
    ← sum_erase_add after1800 count h2016,
    ← sum_erase_add after2016 count h1560,
    ← sum_erase_add after1560 count h1680,
    ← sum_erase_add after1680 count h1440]
  have h1440Count := Nat.add_le_add h gWith_nonsolvable_order1440_le
  have h1680Count := Nat.add_le_add h1440Count gWith_nonsolvable_order1680_le
  have h1560Count := Nat.add_le_add h1680Count gWith_nonsolvable_order1560_le
  have h2016Count := Nat.add_le_add h1560Count gWith_order2016_nonsolvable_le
  have h₁ := Nat.add_le_add h2016Count h1800Count
  have h₂ := Nat.add_le_add h₁ gWith_nonsolvable_order1260_le
  have h₃ := Nat.add_le_add h₂ gWith_order1040_nonsolvable_eq_zero.le
  have h₄ := Nat.add_le_add h₃ gWith_order1620_nonsolvable_le
  exact (Nat.add_le_add h₄ gWith_order1980_nonsolvable_le).trans_eq (by decide +kernel)

/-- The remaining order-1512 nonsolvable count suffices for the strict
cumulative comparison at exponent eleven. -/
theorem cumulative_eleven_of_refined_nonsolvable_residual
    (h : ∑ n ∈ refinedElevenNonsolvableResidualOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n ≤ 325309699712492) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_finiteSeedEleven_after1080_count
    (finiteSeedEleven_sum_le_of_refined_nonsolvable_residual h)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_of_refined_nonsolvable_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_refined_nonsolvable_residual
