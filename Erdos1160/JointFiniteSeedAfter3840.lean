module

public import Erdos1160.JointFiniteSeedAfter1512

import Erdos1160.Order3840Count

/-!
# The finite seed after counting groups of order 3840
-/

public section

open Finset

namespace Erdos1160

/-- The exponent-twelve orders after the normal prime counts and order 3840. -/
noncomputable def finiteSeedTwelveAfter3840Orders : Finset ℕ :=
  finiteSeedTwelveAfterExpandedPrimeOrders.erase 3840

/-- Add the order-3840 count to an upper bound on the remaining orders. -/
theorem finiteSeedTwelve_sum_le_add_order3840 {B : ℕ}
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3840Orders, g n ≤ B) :
    ∑ n ∈ finiteSeedTwelveAfterExpandedPrimeOrders, g n ≤ B + 7014273153336432767 := by
  have hcover : finiteSeedTwelveAfterExpandedPrimeOrders ⊆ finiteSeedTwelveAfter3840Orders ∪ {3840} := by
    intro n hn
    by_cases h : n = 3840
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_erase.mpr ⟨h, hn⟩)
  have hdisj : Disjoint finiteSeedTwelveAfter3840Orders ({3840} : Finset ℕ) := by
    refine disjoint_left.mpr fun n hn hm => ?_
    exact (mem_erase.mp hn).1 (mem_singleton.mp hm)
  calc
    _ ≤ ∑ n ∈ finiteSeedTwelveAfter3840Orders ∪ {3840}, g n := sum_le_sum_of_subset hcover
    _ = (∑ n ∈ finiteSeedTwelveAfter3840Orders, g n) + g 3840 := by
      rw [sum_union hdisj, sum_singleton]
    _ ≤ _ := Nat.add_le_add h12 g_order3840_le

/-- The verified order-3840 count further reduces the exponent-twelve subtotal. -/
theorem finiteCumulative_thirteen_of_expanded_prime_and_order3840
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3840Orders, g n ≤ 412548626330100222815)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_expanded_prime_and_frattini_residual
    ((finiteSeedTwelve_sum_le_add_order3840 h12).trans_eq (by decide +kernel)) h1024

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_expanded_prime_and_order3840' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_expanded_prime_and_order3840
