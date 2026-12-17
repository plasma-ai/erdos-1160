module

public import Erdos1160.JointFiniteSeedAfterTwoHigmanRanks

import Erdos1160.Order2304FaithfulNineCount

/-!
# The two-rank finite seed after counting groups of orders 3840 and 2304
-/

public section

open Finset

namespace Erdos1160

/-- The remaining exponent-twelve orders after the normal prime counts and
the counts at orders 3840 and 2304. -/
noncomputable def finiteSeedTwelveAfter3840And2304Orders : Finset ℕ :=
  finiteSeedTwelveAfter3840Orders.erase 2304

/-- The order-2304 count narrows the subtotal for the finite seed using two Higman ranks. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3840And2304Orders, g n ≤ 388606702982252287469)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 := by
  refine finiteCumulative_thirteen_of_two_higman_ranks_and_order3840 ?_ h1024
  have hcover : finiteSeedTwelveAfter3840Orders ⊆ finiteSeedTwelveAfter3840And2304Orders ∪ {2304} := by
    intro n hn
    by_cases h : n = 2304
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_erase.mpr ⟨h, hn⟩)
  have hdisj : Disjoint finiteSeedTwelveAfter3840And2304Orders ({2304} : Finset ℕ) := by
    refine disjoint_left.mpr fun n hn hm => ?_
    exact (mem_erase.mp hn).1 (mem_singleton.mp hm)
  calc
    _ ≤ ∑ n ∈ finiteSeedTwelveAfter3840And2304Orders ∪ {2304}, g n := sum_le_sum_of_subset hcover
    _ = (∑ n ∈ finiteSeedTwelveAfter3840And2304Orders, g n) + g 2304 := by
      rw [sum_union hdisj, sum_singleton]
    _ ≤ _ := (Nat.add_le_add h12 g_order2304_le_sharp).trans_eq (by decide +kernel)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304
