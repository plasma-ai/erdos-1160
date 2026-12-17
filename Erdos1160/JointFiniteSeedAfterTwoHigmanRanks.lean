module

public import Erdos1160.JointFiniteSeedAfter3840

import all Erdos1160.JointFiniteSeed
import all Erdos1160.JointFiniteSeedAfter1080
import Erdos1160.Order3072DihedralLangCount
import Erdos1160.OrderFourThousandNinetySixDisjointLower

/-!
# The finite seed with the retained rank-seven and rank-eight families
-/

public section

open Finset

namespace Erdos1160

private theorem cumulative_twelve_of_two_higman_ranks
    (hnonpower : ∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n ≤ 705031526854444162226) :
    ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12) := by
  have hcharge := two_mul_cumulativeWithoutPredecessor_le_nonpower (m := 12) (by decide)
  have hbudget : 2 + 3 * 705031526854444162226 ≤ 2 * 1057547290281666243341 := by
    decide +kernel
  have hcount : cumulativeWithoutPredecessor 12 ≤ 1057547290281666243341 := by
    have h := (hcharge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnonpower) 2)).trans hbudget
    omega
  exact cumulative_lt_of_without_predecessor_lt (by decide)
    (hcount.trans_lt Higman.g_four_thousand_ninety_six_disjoint_gap_gt)

/-- The two disjoint Higman families increase the allowance for the
remaining exponent-twelve orders after the order-3840 count. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_order3840
    (h12 : ∑ n ∈ finiteSeedTwelveAfter3840Orders, g n ≤ 550441234406816337175)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 := by
  have hupper := finite_seed_eleven_upper_le
    (finiteSeedEleven_sum_le_of_after1080 finiteSeedElevenAfter1080_sum_le)
  have hcount₁₂ : ∑ n ∈ ({3072} : Finset ℕ), g n ≤ 2 ^ 67 := by
    rw [sum_singleton]
    exact order3072_le_two_pow67_of_order1024 (order1024_le_two_pow56_of_rank_four_five_frattini_residual
      (order1024_rank_four_five_residual_le_of_mixed_thirty_two h1024))
  have horders := finiteSeedTwelve_sum_le_add_expanded_prime (finiteSeedTwelve_sum_le_add_order3840 h12)
  have hresidual := sum_le_of_sdiff
    (singleton_subset_iff.mpr order3072_mem_cumulativeTwelveResidualOrders) horders hcount₁₂
  have hnonpowers := cumulative_twelve_nonpowers_le_add_residual cumulativeWithoutPredecessor_ten_le
    order1536_le_two_pow49 hupper hresidual
  exact finiteCumulative_thirteen_of_early_comparisons cumulative_eleven_lt_proved
    (cumulative_twelve_of_two_higman_ranks (hnonpowers.trans_eq (by decide +kernel)))

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_order3840' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_order3840
