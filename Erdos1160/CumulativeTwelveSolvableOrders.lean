module

public import Erdos1160.FiniteChiefQuotientBounds
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order2592Count
import Erdos1160.Order2916Count
import Erdos1160.Order3136Count
import Erdos1160.Order3888Count
import Erdos1160.Order4000Count

/-!
# Twelve solvable orders in the exponent-twelve residual

The chief-factor recurrence gives direct bounds at seven orders. At the
remaining five, using the checked quotient counts gives sharper bounds.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def directOrders : List ℕ := [2205, 2475, 2744, 3159, 3465, 3675, 4095]

private def quotientOrders : Finset ℕ := {2592, 2916, 3136, 3888, 4000}

/-- Twelve residual orders with verified solvability and group counts. -/
def cumulativeTwelveSolvableOrders : Finset ℕ :=
  {2205, 2475, 2592, 2744, 2916, 3136, 3159, 3465, 3675, 3888, 4000, 4095}

private theorem directOrders_solvable : ∀ n ∈ directOrders.toFinset,
    (0 < n ∧ n ≤ 2 ^ 12) ∧
      (n.primeFactors.card ≤ 2 ∨ (Odd n ∧ ∀ p ∈ n.primeFactors, ¬ p ^ 3 ∣ n)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem directOrders_values :
    directOrders.map (solvableChiefCountTable refinedChiefActionCount 12) =
      [29465300, 29143320, 102299244826, 4728933627286, 16191292, 1199918852, 21561148] := by
  decide +kernel

private theorem directOrders_sum_le : ∑ n ∈ directOrders.toFinset, g n ≤ 4832529152024 := by
  calc
    _ ≤ ∑ n ∈ directOrders.toFinset, solvableChiefCountTable refinedChiefActionCount 12 n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨⟨hlo, hhi⟩, hsolv⟩ := directOrders_solvable n hn
      have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
        rcases hsolv with htwo | ⟨hodd, hcubefree⟩
        · exact isSolvable_of_primeFactors_card_le_two G (hG.symm ▸ htwo)
        · apply isSolvable_of_small_nonmaximal_prime_powers G (hG.symm ▸ hodd)
          rw [hG]
          intro p q hp _ _ _ hcube
          exact hcubefree p (Nat.mem_primeFactors.mpr
            ⟨hp, (dvd_pow_self p (by decide : 3 ≠ 0)).trans hcube, hlo.ne'⟩) hcube
      exact (g_le_solvable_classes_of_cover hcover).trans
        (gWith_solvable_le_chief_count_table refinedChiefActionCount
          gWith_solvable_le_sum_refined_chief_factors 12 n hlo hhi)
    _ = _ := by
      rw [List.sum_toFinset _ (by decide : directOrders.Nodup), directOrders_values]
      decide +kernel

private theorem quotientOrders_sum_le : ∑ n ∈ quotientOrders, g n ≤ 2627849166386841278 := by
  calc
    _ = g 2592 + (g 2916 + (g 3136 + (g 3888 + g 4000))) := by simp [quotientOrders]
    _ ≤ _ := (Nat.add_le_add g_order2592_le (Nat.add_le_add g_order2916_le
      (Nat.add_le_add g_order3136_le (Nat.add_le_add g_order3888_le g_order4000_le)))).trans_eq (by decide)

/-- The twelve orders contribute at most 2,627,853,998,915,993,302 isomorphism classes. -/
theorem cumulative_twelve_solvable_subtotal_le :
    ∑ n ∈ cumulativeTwelveSolvableOrders, g n ≤ 2627853998915993302 := by
  have h : Disjoint directOrders.toFinset quotientOrders := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    decide +kernel
  have hsplit : cumulativeTwelveSolvableOrders = directOrders.toFinset ∪ quotientOrders := by
    decide +kernel
  rw [hsplit, sum_union h]
  exact (Nat.add_le_add directOrders_sum_le quotientOrders_sum_le).trans_eq (by decide)

end Erdos1160

/--
info: 'Erdos1160.cumulative_twelve_solvable_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_solvable_subtotal_le
