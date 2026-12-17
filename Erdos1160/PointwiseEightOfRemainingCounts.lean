module

public import Erdos1160.PointwiseEightArithmetic

import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderOneHundredSixtyTwo
import Erdos1160.OrderOneHundredThirtyTwo
import Erdos1160.OrderTwoHundredFifty
import Erdos1160.OrderTwoHundredTen

/-!
# Additional counts through exponent eight

The normal complement and action counts at five more orders reduce the
exceptional list.
-/

@[expose] public section

namespace Erdos1160

/-- Orders remaining after the additional normal complement and action counts. -/
def pointwiseEightRemainingOrders : Finset ℕ :=
  pointwiseEightExceptionalOrders \ {132, 147, 162, 210, 250}

/-- The remaining counts suffice for the pointwise comparison through exponent eight. -/
theorem pointwise_le_eight_of_remaining_counts
    (hcounts : ∀ n ∈ pointwiseEightRemainingOrders, g n ≤ 20940)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 8) : g n ≤ g (2 ^ m) := by
  apply pointwise_le_eight_of_exceptional_counts _ hn hnm hm
  intro k hk
  by_cases h132 : k = 132
  · rw [h132]; exact g_one_hundred_thirty_two_le.trans (by decide)
  by_cases h147 : k = 147
  · rw [h147]; exact g_one_hundred_forty_seven_le.trans (by decide)
  by_cases h162 : k = 162
  · rw [h162]; exact g_one_hundred_sixty_two_le.trans (by decide)
  by_cases h210 : k = 210
  · rw [h210]; exact g_two_hundred_ten_le.trans (by decide)
  by_cases h250 : k = 250
  · rw [h250]; exact g_two_hundred_fifty_le.trans (by decide)
  exact hcounts k (Finset.mem_sdiff.mpr ⟨hk, by simp [h132, h147, h162, h210, h250]⟩)

/--
info: 'Erdos1160.pointwise_le_eight_of_remaining_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_eight_of_remaining_counts

end Erdos1160
