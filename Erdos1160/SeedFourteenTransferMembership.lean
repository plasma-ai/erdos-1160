module

public import Erdos1160.SeedFourteenTransferLedger
import all Erdos1160.CumulativeFourteenPrimeResidual
import all Erdos1160.CumulativeElevenUpperHalfRegular

public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private noncomputable def residualEntry (r : TransferRow) : Bool :=
  decide (8193 ≤ r.order ∧ r.order < 16384) && (regularPrime r.order).isNone

private theorem first_residual : transferRows1.all residualEntry = true := by decide +kernel

private theorem second_residual : transferRows2.all residualEntry = true := by decide +kernel

private theorem third_residual : transferRows3.all residualEntry = true := by decide +kernel

theorem certifiedTransferOrders_subset_residual : certifiedTransferOrders ⊆ residual := by
  intro n hn
  change n ∈ (certifiedTransferRows.map TransferRow.order).toFinset at hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  have hall : certifiedTransferRows.all residualEntry = true := by
    simp only [certifiedTransferRows, List.all_append, first_residual, second_residual, third_residual,
      Bool.and_self]
  obtain ⟨hi, hnone⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall r hr)
  exact mem_filter.mpr ⟨mem_Ico.mpr (of_decide_eq_true hi), hnone⟩

end Erdos1160.SeedFourteen
