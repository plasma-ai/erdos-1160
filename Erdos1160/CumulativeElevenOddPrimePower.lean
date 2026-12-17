module

public import Erdos1160.CumulativeElevenNormalPrimePower
public import Erdos1160.CumulativeElevenMixedPrimeSquare
public import Erdos1160.Order1750Count

/-!
# The exponent eleven subtotal for normal odd prime-power kernels
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos1160

/-- Thirty-four upper-half orders whose group counts use normal odd
Sylow subgroups of prime-power order. -/
def cumulativeElevenOddPrimePowerOrders : Finset ℕ :=
  insert 1750 (cumulativeElevenNormalPrimePowerOrders ∪ cumulativeElevenMixedPrimeSquareOrders)

theorem cumulativeElevenOddPrimePowerOrders_subset :
    cumulativeElevenOddPrimePowerOrders ⊆ (Ico 1025 2048).erase 1536 := by
  decide +kernel

theorem cumulativeElevenOddPrimePowerOrders_card :
    cumulativeElevenOddPrimePowerOrders.card = 34 := by
  decide +kernel

/-- These orders contribute at most 2,699,787,051,248 classes. -/
theorem cumulativeElevenOddPrimePowerOrders_sum_le :
    ∑ n ∈ cumulativeElevenOddPrimePowerOrders, g n ≤ 2699787051248 := by
  have hd : Disjoint cumulativeElevenNormalPrimePowerOrders cumulativeElevenMixedPrimeSquareOrders := by
    decide +kernel
  have hn : 1750 ∉ cumulativeElevenNormalPrimePowerOrders ∪ cumulativeElevenMixedPrimeSquareOrders := by
    decide +kernel
  rw [cumulativeElevenOddPrimePowerOrders, sum_insert hn, sum_union hd]
  exact Nat.add_le_add g_order1750_le (Nat.add_le_add
    sum_g_cumulativeElevenNormalPrimePowerOrders_le cumulativeElevenMixedPrimeSquareOrders_sum_le)

/-- The checked odd prime-power orders can be removed from the exponent
eleven upper-half subtotal, with their verified contribution reserved. -/
theorem cumulativeElevenOtherUpperOrders_le_of_without_odd_prime_powers
    (h : ∑ n ∈ (Ico 1025 2048).erase 1536 \ cumulativeElevenOddPrimePowerOrders, g n ≤
      560250166370064) :
    ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ 2 ^ 49 := by
  rw [← sum_sdiff cumulativeElevenOddPrimePowerOrders_subset]
  calc
    _ ≤ 560250166370064 + 2699787051248 :=
      Nat.add_le_add h cumulativeElevenOddPrimePowerOrders_sum_le
    _ = 2 ^ 49 := by decide

end Erdos1160

/-- info: 'Erdos1160.cumulativeElevenOtherUpperOrders_le_of_without_odd_prime_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulativeElevenOtherUpperOrders_le_of_without_odd_prime_powers
