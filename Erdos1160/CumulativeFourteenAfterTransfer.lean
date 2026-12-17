module

public import Erdos1160.SeedFourteenTransferLedger
public import Erdos1160.CumulativeFourteenFortySevenAdapter

public section

open Finset

namespace Erdos1160.SeedFourteen

private theorem charge_transfer_orders (s t counted : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      (∑ n ∈ s \ counted, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t \ counted, gWith (fun G => ¬ Group.IsSolvable G) n) + ∑ n ∈ counted, g n := by
  let f := gWith (fun G => Group.IsSolvable G)
  let h := gWith (fun G => ¬ Group.IsSolvable G)
  have hs := sum_inter_add_sum_sdiff s counted f
  have ht := sum_inter_add_sum_sdiff t counted h
  have hf := sum_le_sum_of_subset (f := f) (inter_subset_right : s ∩ counted ⊆ counted)
  have hh := sum_le_sum_of_subset (f := h) (inter_subset_right : t ∩ counted ⊆ counted)
  have he : (∑ n ∈ counted, g n) = (∑ n ∈ counted, f n) + ∑ n ∈ counted, h n := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => g_eq_solvable_add_nonsolvable n
  change (∑ n ∈ s, f n) + (∑ n ∈ t, h n) ≤
    (∑ n ∈ s \ counted, f n) + (∑ n ∈ t \ counted, h n) + ∑ n ∈ counted, g n
  omega

private theorem transfer_budget {f r k c : ℕ} (hf : f ≤ r + k)
    (hk : k ≤ 11806160661011281765707441275875568)
    (hr : 2 * r + c ≤ 16185588614332417310715959209396862208) :
    2 * f + c ≤ 16209200935654439874247374091948613344 := by omega

/-- The transfer ledger charges each covered order once across the two families. -/
theorem finiteCumulative_fifteen_of_after_transfer
    (h₁₃ : (∑ n ∈ SeedThirteen.remainingEvenNonsolvableLedger, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369)
    (h₁₄ : 2 * ((∑ n ∈ solvableResidual \ certifiedTransferOrders, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual \ certifiedTransferOrders, gWith (fun G => ¬ Group.IsSolvable G) n)) + g 12288 ≤
      16185588614332417310715959209396862208) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_two_ledgers h₁₃
    (transfer_budget (charge_transfer_orders solvableResidual nonsolvableResidual certifiedTransferOrders)
      (certifiedTransferOrders_sum_le (SeedThirteen.residual_sum_le h₁₃)) h₁₄)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_transfer
