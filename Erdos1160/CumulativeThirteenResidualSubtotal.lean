module

public import Erdos1160.CumulativeThirteenNonsolvableLedger
import all Erdos1160.CumulativeThirteenNonsolvableLedger
import all Erdos1160.CumulativeThirteenSolvableCoverage
import all Erdos1160.CumulativeThirteenAfter5376And6912
import all Erdos1160.CumulativeThirteenAfterEvenNonsolvableBlock
import all Erdos1160.CumulativeThirteenAfter4608
import all Erdos1160.CumulativeThirteenAfter6400And7680
import all Erdos1160.CumulativeThirteenAfter6144
import all Erdos1160.CumulativeThirteenAfter5120And7168
import all Erdos1160.CumulativeThirteenAfter6561
import all Erdos1160.CumulativeThirteenAfterTransfer
import all Erdos1160.CumulativeThirteenStructuralResidual

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem family_subtotals_of_bounds (f b capC capX : ℕ → ℕ) (S N C T X : Finset ℕ)
    (hC : ∀ n ∈ C, f n ≤ capC n) (hT : ∀ n ∈ T, b n = 0) (hX : ∀ n ∈ X, b n ≤ capX n)
    (hcapC : ∑ n ∈ C, capC n = 506977044039339253380740478)
    (hcapX : ∑ n ∈ X, capX n = 12551212326479768039906880)
    (h : (∑ n ∈ S \ C, f n) + (∑ n ∈ (N \ T) \ X, b n) ≤ 7561843592449194226941800892) :
    (∑ n ∈ S, f n) + (∑ n ∈ N, b n) ≤ 8081371848815013248362448250 := by
  have hs := remove_bounded_orders S C f capC hC
  have hzero := remove_bounded_orders N T b (fun _ => 0) fun n hn => (hT n hn).le
  have hsixty := remove_bounded_orders (N \ T) X b capX hX
  rw [hcapC] at hs
  rw [hcapX] at hsixty
  simp only [sum_const_zero, add_zero] at hzero
  exact add_subtotals hs hzero hsixty h

private theorem family_subtotals_of_covered_orders
    (h : (∑ n ∈ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
        7561843592449194226941800892) :
    (∑ n ∈ solvableResidual, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
        8081371848815013248362448250 := by
  rw [remainingSolvableOrders, remainingNonsolvableOrders] at h
  exact family_subtotals_of_bounds _ _ _ _ _ _ _ _ _
    (fun _ hn => solvable_le_of_mem_coveredSolvableOrders hn)
    (fun _ hn => nonsolvable_eq_zero_of_mem_transferZeroOrders hn)
    (fun _ hn => nonsolvable_le_of_mem_singleSixtyOrders hn)
    solvable_subtotal single_sixty_subtotal h

/-- The upper-interval residual cost at exponent thirteen, also used to
bound the prefix of the comparison at exponent fourteen. -/
theorem residual_sum_le
    (h : (∑ n ∈ remainingEvenNonsolvableLedger, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369) :
    (∑ n ∈ residual, g n) ≤ 9626303488418783419313522042 := by
  have hn : (∑ n ∈ residual \ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hn => nonsolvable_zero (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2
  apply family_sum_le residual solvableResidual nonsolvableResidual (filter_subset _ _)
    (filter_subset _ _) small_solvable_sum hn
  apply family_subtotals_of_covered_orders
  apply charge_solvable remainingSolvableOrders remainingNonsolvableOrders
  apply add_sum_gWith_nonsolvable_le_of_filter_even remainingNonsolvableOrders
  apply charge_binary_prime_rows
  apply charge_order6144
  apply charge_two_solvable_rows
  apply charge_order4608
  apply charge_even_nonsolvable_block
  apply charge_last_solvable_counts
  exact charge_empty remainingSolvableOrders_after_counts _
    (count_before_incidence remaining_even_nonsolvable_subset (sum_with_counted_orders _ h))

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.residual_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.residual_sum_le
