module

public import Erdos1160.SeedFourteenTransferRows1
public import Erdos1160.SeedFourteenTransferRows2
public import Erdos1160.SeedFourteenTransferRows3
import Mathlib.Data.List.Chain

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def certifiedTransferRows : List TransferRow := transferRows1 ++ transferRows2 ++ transferRows3

def certifiedTransferOrders : Finset ℕ := transferOrders certifiedTransferRows

theorem card_certifiedTransferOrders : certifiedTransferOrders.card = 211 := by
  let xs := certifiedTransferRows.map TransferRow.order
  have hc : xs.IsChain (· < ·) := by decide +kernel
  have hd : xs.Nodup := (List.isChain_iff_pairwise.mp hc).imp fun h => Nat.ne_of_lt h
  exact (List.toFinset_card_of_nodup hd).trans (by decide +kernel)

private theorem transferCost_append (xs ys : List TransferRow) :
    transferCost (xs ++ ys) = transferCost xs + transferCost ys := by
  simp only [transferCost, List.map_append, List.sum_append]

theorem certifiedTransferOrders_sum_le
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    (∑ n ∈ certifiedTransferOrders, g n) ≤ 11806160661011281765707441275875568 := by
  have hc : certifiedTransferRows.all TransferRow.check = true := by
    simp only [certifiedTransferRows, List.all_append, transferRows1_check, transferRows2_check,
      transferRows3_check, Bool.and_self]
  have hcost : transferCost certifiedTransferRows = 11806160661011281765707441275875568 := by
    rw [certifiedTransferRows, transferCost_append, transferCost_append, transferRows1_cost,
      transferRows2_cost, transferRows3_cost]
  exact (sum_transferOrders_le hc hprev).trans_eq hcost

end Erdos1160.SeedFourteen
