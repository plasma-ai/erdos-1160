module

public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks
public import Erdos1160.OrderOneHundredTwentyEightPackedIndexedCertificate
public import Erdos1160.OrderThirtyTwoPackedRightProducts

/-!
# Packed production checks for the order-128 certificates
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

/-- Check a production chart using its packed table and indexed pivot rows. -/
abbrev PackedChecked (c : Order128RootChart) : Prop :=
  c.ValidWithPackedIndexedRows (order32PackedRightProductsCode c.parentIndex) c.rightProducts

/-- The packed production checks imply the common chart validity predicate. -/
theorem checked_of_packed (c : Order128RootChart) (hc : c.PackedChecked) : c.Checked :=
  c.validWithPrefix_of_packed_indexed_rows _ _ (order32PackedRightProductsCode_valid _) hc

end Erdos1160.Order128RootChart
