module

public import Erdos1160.OrderOneHundredTwentyEightIndexedCertificate
public import Erdos1160.OrderOneHundredTwentyEightParentColumnCodeChecks
public import Erdos1160.OrderSixtyFourPackedRootProducts

/-!
# Indexed certificates over packed quotient products
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

/-- The position of the recorded quotient root within its parent. -/
def rootPosition (c : Order128RootChart) : ℕ :=
  (order64OrbitChart c.parentIndex).nonsplitRoots.idxOf c.parentRoot

/-- Combine the indexed pivots with the saved order-64 column code. -/
def ValidWithPackedIndexedRows (c : Order128RootChart) (table : ℕ) (step : Fin 64 → Fin c.rank → Fin 64) :
    Prop :=
  let k := c.rootPosition
  let entry := order128StoredParentColumn c.parentIndex k
  k < (order128StoredParentColumns c.parentIndex).size ∧ entry.1 = c.parentRoot ∧
    c.ValidWithIndexedRows (packedOrder64RootProduct c.parentIndex table entry.2) step

instance (c : Order128RootChart) (table : ℕ) (step : Fin 64 → Fin c.rank → Fin 64) :
    Decidable (c.ValidWithPackedIndexedRows table step) := by
  unfold ValidWithPackedIndexedRows
  infer_instance

/-- Packed product tables and indexed pivots validate the prefix certificate. -/
theorem validWithPrefix_of_packed_indexed_rows (c : Order128RootChart) (table : ℕ)
    (step : Fin 64 → Fin c.rank → Fin 64) (ht : PackedParentProductsMatch c.parentIndex table)
    (hc : c.ValidWithPackedIndexedRows table step) : c.ValidWithPrefixProducts step := by
  obtain ⟨hpos, hroot, hrows⟩ := hc
  have hcode := order128StoredParentColumn_spec c.parentIndex ⟨c.rootPosition, hpos⟩
  change (order128StoredParentColumn c.parentIndex c.rootPosition).2 =
    order64ColumnCode c.parentIndex (order128StoredParentColumn c.parentIndex c.rootPosition).1 at hcode
  rw [hroot] at hcode
  exact c.validWithPrefix_of_indexed_rows _ _ (packedOrder64RootProduct_eq _ _ _ _ ht hcode) hrows

/-- The packed product table and indexed pivot data give the fixed-quotient cap. -/
theorem extension_count_le_of_packed_indexed_rows (c : Order128RootChart) (table : ℕ)
    (step : Fin 64 → Fin c.rank → Fin 64) (ht : PackedParentProductsMatch c.parentIndex table)
    (hc : c.ValidWithPackedIndexedRows table step)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf))
      128 ≤ 2 ^ c.freeCount :=
  c.extension_count_le_of_prefix_products step (c.validWithPrefix_of_packed_indexed_rows table step ht hc) hf

/-- info: 'Erdos1160.Order128RootChart.extension_count_le_of_packed_indexed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le_of_packed_indexed_rows

end Erdos1160.Order128RootChart
