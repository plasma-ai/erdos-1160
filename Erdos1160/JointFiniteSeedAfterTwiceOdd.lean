module

public import Erdos1160.CumulativeTwelveTwiceOdd
public import Erdos1160.JointFiniteSeedAfterTwelveCountBatches
public import Erdos1160.Order1024RankFourFiveSmallCenterResidual

/-!
# The exponent-twelve seed after the twice-odd count
-/

public section

open Finset

namespace Erdos1160

/-- The upper-half orders left after the eighteen twice-odd rows. -/
noncomputable def finiteSeedTwelveAfterTwiceOddOrders : Finset ℕ :=
  finiteSeedTwelveRemainingOrders \ cumulativeTwelveTwiceOddOrders

/-- The remaining upper-half subtotal and the rank-four and rank-five
order-1024 residual suffice for the strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_twice_odd_and_small_center_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTwiceOddOrders, g n ≤ 274862743515923735401)
    (h1024 : gWith Order1024RankFourFiveSmallCenterResidual 1024 ≤ 18307974584784822) :
    FiniteCumulative 13 := by
  refine finiteCumulative_thirteen_of_two_higman_ranks_and_combined_counts ?_
    (order1024_mixed_thirty_two_residual_le_of_counted_sixteenTwoTwo
      (order1024_sixteenTwoTwo_residual_le_of_small_center_residual h1024))
  have hcover : finiteSeedTwelveRemainingOrders ⊆
      finiteSeedTwelveAfterTwiceOddOrders ∪ cumulativeTwelveTwiceOddOrders := by
    intro n hn
    by_cases h : n ∈ cumulativeTwelveTwiceOddOrders
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, h⟩)
  have hdisj : Disjoint finiteSeedTwelveAfterTwiceOddOrders cumulativeTwelveTwiceOddOrders := by
    exact disjoint_left.mpr fun _ hs h => (mem_sdiff.mp hs).2 h
  calc
    _ ≤ ∑ n ∈ finiteSeedTwelveAfterTwiceOddOrders ∪ cumulativeTwelveTwiceOddOrders, g n :=
      sum_le_sum_of_subset hcover
    _ = (∑ n ∈ finiteSeedTwelveAfterTwiceOddOrders, g n) +
        ∑ n ∈ cumulativeTwelveTwiceOddOrders, g n := by rw [sum_union hdisj]
    _ ≤ _ := (Nat.add_le_add h12 cumulative_twelve_twice_odd_subtotal_le).trans_eq (by decide +kernel)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_twice_odd_and_small_center_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_twice_odd_and_small_center_residual
