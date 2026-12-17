module

public import Erdos1160.Order3072RankWeighted
public import Erdos1160.JointFiniteSeedAfterTransferOrders
import all Erdos1160.JointFiniteSeed
import all Erdos1160.JointFiniteSeedAfter1080
import all Erdos1160.JointFiniteSeedAfterTwoHigmanRanks
import all Erdos1160.JointFiniteSeedAfterTwelveCountBatches
import all Erdos1160.JointFiniteSeedAfter3500
import all Erdos1160.JointFiniteSeedAfter3968
import all Erdos1160.JointFiniteSeedAfterSolvableOrders
import all Erdos1160.JointFiniteSeedAfter3456
import all Erdos1160.JointFiniteSeedAfterTwiceOdd
import all Erdos1160.JointFiniteSeedAfter3840And2304

/-!
# The exponent-twelve seed with rank-sensitive normal Sylow counts at order 3072
-/

public section

open Finset

namespace Erdos1160

private theorem sum_le_add_removed (s t : Finset ℕ) {a b : ℕ}
    (h : ∑ n ∈ s \ t, g n ≤ a) (ht : ∑ n ∈ t, g n ≤ b) : ∑ n ∈ s, g n ≤ a + b := by
  have hcover : s ⊆ (s \ t) ∪ t := by
    intro n hn
    by_cases hmem : n ∈ t
    · exact mem_union_right _ hmem
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, hmem⟩)
  have hdisj : Disjoint (s \ t) t := disjoint_left.mpr fun _ hs hm => (mem_sdiff.mp hs).2 hm
  exact (sum_le_sum_of_subset (f := g) hcover).trans ((sum_union hdisj).le.trans (Nat.add_le_add h ht))

private theorem sum_le_add_erased (s : Finset ℕ) (n : ℕ) {a b : ℕ}
    (h : ∑ k ∈ s.erase n, g k ≤ a) (hn : g n ≤ b) : ∑ k ∈ s, g k ≤ a + b := by
  apply sum_le_add_removed s {n}
  · simpa only [sdiff_singleton_eq_erase] using h
  · simpa only [sum_singleton] using hn

/-- The rank-sensitive estimate at order 3072 and the remaining subtotal give the
strict comparison through exponent twelve. -/
theorem finiteCumulative_thirteen_of_transfer_orders_and_weighted_rank_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTransferOrders, g n ≤ 206578855499966877470)
    (h1024 : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith (Order1024UncountedRank 5) 1024 ≤ 36040959558165941960) : FiniteCumulative 13 := by
  have h63 := finiteSeedTwelve_sum_le_of_transfer_orders h12
  have h75 := sum_le_after_solvable_orders finiteSeedTwelveAfter3968Orders solvableOrders_subset h63
  have h78 := sum_le_after_further_counts finiteSeedTwelveAfter3500Orders furtherOrders_subset h75
  have h81 := sum_le_of_remaining_orders finiteSeedTwelveAfterTwiceOddOrders countedOrders_subset h78
  have h99 := sum_le_add_removed finiteSeedTwelveRemainingOrders cumulativeTwelveTwiceOddOrders h81
    cumulative_twelve_twice_odd_subtotal_le
  have hbatches := sum_le_add_removed finiteSeedTwelveAfter3456Orders countedTwelveOrders h99 countedTwelveOrders_sum_le
  have h3456 := sum_le_add_erased finiteSeedTwelveAfter3840And2304Orders 3456 hbatches g_order3456_le
  have h2304 := sum_le_add_erased finiteSeedTwelveAfter3840Orders 2304 h3456 g_order2304_le_sharp
  have horders := finiteSeedTwelve_sum_le_add_expanded_prime (finiteSeedTwelve_sum_le_add_order3840 h2304)
  have hupper := finite_seed_eleven_upper_le
    (finiteSeedEleven_sum_le_of_after1080 finiteSeedElevenAfter1080_sum_le)
  have h3072 : ∑ n ∈ ({3072} : Finset ℕ), g n ≤ 2 ^ 67 := by
    rw [sum_singleton]
    exact order3072_le_two_pow67_of_weighted_residual h1024
  have hsubtotal := sum_le_of_sdiff
    (singleton_subset_iff.mpr order3072_mem_cumulativeTwelveResidualOrders) horders h3072
  have hnonpowers := cumulative_twelve_nonpowers_le_add_residual cumulativeWithoutPredecessor_ten_le
    order1536_le_two_pow49 hupper hsubtotal
  exact finiteCumulative_thirteen_of_early_comparisons cumulative_eleven_lt_proved
    (cumulative_twelve_of_two_higman_ranks (hnonpowers.trans_eq (by decide +kernel)))

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_transfer_orders_and_weighted_rank_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_transfer_orders_and_weighted_rank_residual
