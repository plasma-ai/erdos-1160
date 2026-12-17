module

public import Erdos1160.StrictSevenRefinedBudget

import all Erdos1160.StrictSevenRefinedBudget

/-!
# Separating four further orders in the exponent-seven subtotal

The ordinary prefix certificate still applies to the other orders. This
leaves the four improved small-order bounds available as separate inputs.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders with new bounds beyond the revised prefix certificate. -/
noncomputable def cumulativeSevenExtraOrders : Finset ℕ := {24, 56, 88, 104}

/-- The original ordinary estimates cover the subtotal outside the ten listed orders. -/
theorem cumulative_seven_without_predecessor_le_747_add :
    cumulativeWithoutPredecessor 7 ≤
      747 + (∑ n ∈ cumulativeSevenUnbudgetedOrders, g n) + (∑ n ∈ cumulativeSevenExtraOrders, g n) := by
  let s := (Ico 1 128).erase 64
  let E := cumulativeSevenUnbudgetedOrders ∪ cumulativeSevenExtraOrders
  have hsubset : E ⊆ s := by decide +kernel
  have hfilter : s.filter (fun n => n ∈ E) = E := by
    ext n
    simp only [mem_filter]
    exact ⟨And.right, fun hn => ⟨hsubset hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not s (fun n => n ∈ E) g
  have hdisjoint : Disjoint cumulativeSevenUnbudgetedOrders cumulativeSevenExtraOrders := by decide +kernel
  rw [hfilter, show E = _ from rfl, sum_union hdisjoint] at hsplit
  have hbound : ∑ n ∈ s with n ∉ E, g n ≤ 747 := calc
    _ ≤ ∑ n ∈ s with n ∉ E, revisedCap n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hs, he⟩ := mem_filter.mp hn
      obtain ⟨h64, hn⟩ := mem_erase.mp hs
      exact g_le_revised_seven_cap hn h64 (fun h => he (mem_union.mpr (Or.inl h)))
    _ = _ := by decide +kernel
  change (∑ n ∈ s, g n) ≤ _
  omega

end Erdos1160

/-- info: 'Erdos1160.cumulative_seven_without_predecessor_le_747_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_seven_without_predecessor_le_747_add
