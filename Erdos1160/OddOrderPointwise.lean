module

public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.OddMixedPointwiseMiddle
public import Erdos1160.OddPrimePowerPointwise
public import Erdos1160.TernaryRankPresentationCount
import OddOrder.FeitThompson

/-!
# The pointwise comparison for odd orders
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Every odd order up to `2^m` satisfies the pointwise comparison for `m ≥ 27`. -/
theorem g_odd_le_g_two_pow_of_twentySeven_le {n m : ℕ} (hodd : Odd n)
    (hnm : n ≤ 2 ^ m) (hm : 27 ≤ m) : g n ≤ g (2 ^ m) := by
  classical
  rcases hnm.lt_or_eq with hlt | rfl
  · have hmember : n ∈ (Ico 1 (2 ^ m)).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hodd.pos, hlt⟩, hodd⟩
    have hsingle : g n ≤ ∑ k ∈ Ico 1 (2 ^ m) with Odd k, g k :=
      single_le_sum (fun k _ => Nat.zero_le (g k)) hmember
    have hbudget := odd_orders_bound_higman_of_prime_power_budget hm
      (oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved)
      (mixedOddOrderCountBound_of_relator_fibers
        (fun G ho => OddOrder.feitThompson (G := G) ho) oddElementaryRelatorFiberBound)
    have hlower : (2 : ℝ) ^ higmanExponent m ≤ g (2 ^ m) := higman_lower_bound (by omega)
    have hsum : (∑ k ∈ Ico 1 (2 ^ m) with Odd k, (g k : ℝ)) ≤ g (2 ^ m) := by
      have hnonneg : 0 ≤ ∑ k ∈ Ico 1 (2 ^ m) with Odd k, (g k : ℝ) := by positivity
      linarith only [hbudget, hlower, hnonneg]
    exact hsingle.trans (by exact_mod_cast hsum)
  · exact le_rfl

/-- Every odd order up to `2^m` satisfies the pointwise comparison for `m ≥ 16`. -/
theorem g_odd_le_g_two_pow_of_sixteen_le {n m : ℕ} (hodd : Odd n)
    (hnm : n ≤ 2 ^ m) (hm : 16 ≤ m) : g n ≤ g (2 ^ m) := by
  by_cases hm' : 27 ≤ m
  · exact g_odd_le_g_two_pow_of_twentySeven_le hodd hnm hm'
  by_cases hn : n = 1
  · rw [hn, g_one]
    exact one_le_g (Nat.two_pow_pos _)
  by_cases hp : IsPrimePow n
  · obtain ⟨p, e, hprime, he, rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hp2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ dvd_pow_self p he.ne')
    exact g_odd_prime_pow_le_g_two_pow hprime (by have := hprime.two_le; omega) hnm hm
  · exact g_mixed_odd_le_g_two_pow_middle (by have := hodd.pos; omega) hodd hp hnm hm (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_odd_le_g_two_pow_of_twentySeven_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_of_twentySeven_le

/-- info: 'Erdos1160.g_odd_le_g_two_pow_of_sixteen_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_odd_le_g_two_pow_of_sixteen_le
