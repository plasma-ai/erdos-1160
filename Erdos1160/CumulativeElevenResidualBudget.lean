module

public import Erdos1160.CumulativeElevenHeavyEvenCounts
public import Erdos1160.CumulativeElevenOddPrimePower
public import Erdos1160.CumulativeElevenTransfer
public import Erdos1160.CumulativeElevenUpperHalfRegular
public import Erdos1160.CumulativeTenFromNextSubtotal
public import Erdos1160.Order1152Count
public import Erdos1160.Order1536Count
public import Erdos1160.OrderNineteenEightyFour
public import Erdos1160.Order1944Count
public import Erdos1160.OrderTwoThousandTwentyFive

/-!
# The remaining upper-half budget at exponent eleven

Combine the checked prime-power, transfer, and large binary group counts
with the normal prime-order Sylow contribution.
-/

public section

open Finset

namespace Erdos1160

private def countedAdditionalOrders : Finset ℕ := {1152, 1280, 1792, 1944, 1984, 2025}

private def countedOrders : Finset ℕ :=
  cumulativeElevenOddPrimePowerOrders ∪ cumulativeElevenTransferOrders ∪ countedAdditionalOrders

/-- Orders still needed in the exponent-eleven upper-half comparison. -/
def cumulativeElevenOutstandingOrders : Finset ℕ :=
  cumulativeElevenResidualOrders \ countedOrders

private theorem sum_g_union_le (s t : Finset ℕ) :
    (∑ n ∈ s ∪ t, g n) ≤ (∑ n ∈ s, g n) + ∑ n ∈ t, g n := by
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private theorem counted_additional_orders_sum_le : (∑ n ∈ countedAdditionalOrders, g n) ≤ 48064182406920 := by
  rw [countedAdditionalOrders, sum_insert (by decide : 1152 ∉ ({1280, 1792, 1944, 1984, 2025} : Finset ℕ)),
    sum_insert (by decide : 1280 ∉ ({1792, 1944, 1984, 2025} : Finset ℕ)),
    sum_insert (by decide : 1792 ∉ ({1944, 1984, 2025} : Finset ℕ)),
    sum_insert (by decide : 1944 ∉ ({1984, 2025} : Finset ℕ)),
    sum_insert (by decide : 1984 ∉ ({2025} : Finset ℕ)), sum_singleton,
    ← Nat.add_assoc (g 1280) (g 1792)]
  exact Nat.add_le_add g_order1152_le
    (Nat.add_le_add order1280_add_order1792_count_le
      (Nat.add_le_add g_order1944_le (Nat.add_le_add g_order1984_le g_order2025_le)))

private theorem counted_orders_sum_le :
    (∑ n ∈ countedOrders, g n) ≤ 50763999574878 := by
  unfold countedOrders
  exact (sum_g_union_le _ _).trans (Nat.add_le_add
    ((sum_g_union_le _ _).trans (Nat.add_le_add
      cumulativeElevenOddPrimePowerOrders_sum_le cumulative_eleven_transfer_subtotal_le))
    counted_additional_orders_sum_le)

/-- A subtotal is bounded by its part outside a set and the sum on that set. -/
theorem sum_g_le_add_of_sdiff {s t : Finset ℕ} {a b : ℕ}
    (hrest : ∑ n ∈ s \ t, g n ≤ a) (hcount : ∑ n ∈ t, g n ≤ b) :
    ∑ n ∈ s, g n ≤ a + b := by
  calc
    _ = (∑ n ∈ s \ (s ∩ t), g n) + ∑ n ∈ s ∩ t, g n :=
      (sum_sdiff inter_subset_left).symm
    _ = (∑ n ∈ s \ t, g n) + ∑ n ∈ s ∩ t, g n := by
      rw [sdiff_inter_self_left]
    _ ≤ _ := Nat.add_le_add hrest
      ((sum_le_sum_of_subset inter_subset_right).trans hcount)

/-- The checked contributions and the remaining sum fit the upper-half budget. -/
theorem cumulative_eleven_other_upper_le_of_outstanding_orders
    (h : ∑ n ∈ cumulativeElevenOutstandingOrders, g n ≤ 512094060315810) :
    (∑ n ∈ (Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  exact cumulative_eleven_other_upper_le_two_pow49_of_residual
    (sum_g_le_add_of_sdiff (s := cumulativeElevenResidualOrders) (t := countedOrders)
      h counted_orders_sum_le)

/-- The exponent-eleven comparison follows from the prefix bound and the
remaining upper-half counts. -/
theorem cumulative_eleven_of_prefix_and_outstanding_orders
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 164515763598358)
    (h : ∑ n ∈ cumulativeElevenOutstandingOrders, g n ≤ 512094060315810) :
    ∑ n ∈ Ico 1 2048, g n < g 2048 :=
  cumulative_eleven_of_loose_count_bounds hprefix order1536_le_two_pow49
    (cumulative_eleven_other_upper_le_of_outstanding_orders h)

/-- info: 'Erdos1160.cumulative_eleven_of_prefix_and_outstanding_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_of_prefix_and_outstanding_orders

end Erdos1160
