module

public import Erdos1160.JointFiniteSeedAfter3840And2304

import Erdos1160.Order3456Count

/-!
# The two-rank finite seed after counting groups of orders 3840, 2304 and 3456
-/

public section

open Finset

namespace Erdos1160

/-- The remaining exponent-twelve orders after the normal prime counts and
the counts at orders 3840, 2304 and 3456. -/
noncomputable def finiteSeedTwelveAfter3456Orders : Finset ℕ :=
  finiteSeedTwelveAfter3840And2304Orders.erase 3456

/-- The order-3456 count narrows the subtotal for the finite seed using two Higman ranks. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_order3456
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3456Orders, g n ≤ 281384652139896536294)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 := by
  refine finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304 ?_ h1024
  have hcover : finiteSeedTwelveAfter3840And2304Orders ⊆ finiteSeedTwelveAfter3456Orders ∪ {3456} := by
    intro n hn
    by_cases h : n = 3456
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_erase.mpr ⟨h, hn⟩)
  have hdisj : Disjoint finiteSeedTwelveAfter3456Orders ({3456} : Finset ℕ) := by
    refine disjoint_left.mpr fun n hn hm => ?_
    exact (mem_erase.mp hn).1 (mem_singleton.mp hm)
  calc
    _ ≤ ∑ n ∈ finiteSeedTwelveAfter3456Orders ∪ {3456}, g n := sum_le_sum_of_subset hcover
    _ = (∑ n ∈ finiteSeedTwelveAfter3456Orders, g n) + g 3456 := by
      rw [sum_union hdisj, sum_singleton]
    _ ≤ _ := (Nat.add_le_add h12 g_order3456_le).trans_eq (by decide +kernel)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_order3456' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_order3456
