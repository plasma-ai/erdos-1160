module

public import Erdos1160.CumulativeElevenFullIndexCounts
public import Erdos1160.CumulativeElevenPrimeTransfer
public import Erdos1160.CumulativeElevenTwiceOdd

/-!
# Prime-order Sylow transfer accounts for twenty upper-half orders
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The upper-half orders counted using prime-order Sylow transfer. -/
def cumulativeElevenTransferOrders : Finset ℕ :=
  cumulativeElevenFullIndexOrders ∪ cumulativeElevenPrimeTransferOrders ∪
    {1050, 1350, 1470, 1890}

/-- The twenty transfer orders contribute at most 30116710 classes. -/
theorem cumulative_eleven_transfer_subtotal_le :
    (∑ n ∈ cumulativeElevenTransferOrders, g n) ≤ 30116710 := by
  unfold cumulativeElevenTransferOrders
  rw [sum_union (by decide : Disjoint
    (cumulativeElevenFullIndexOrders ∪ cumulativeElevenPrimeTransferOrders)
    ({1050, 1350, 1470, 1890} : Finset ℕ))]
  rw [sum_union (by decide : Disjoint cumulativeElevenFullIndexOrders
    cumulativeElevenPrimeTransferOrders)]
  exact Nat.add_le_add
    (Nat.add_le_add cumulative_eleven_full_index_subtotal_le cumulative_eleven_prime_transfer_subtotal_le)
    cumulative_eleven_twice_odd_subtotal

/--
info: 'Erdos1160.cumulative_eleven_transfer_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_transfer_subtotal_le

end Erdos1160
