module

public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock20
public import Erdos1160.OrderOneHundredTwentyEightPackedCertificateChecks

import Mathlib.Tactic.FinCases

/-!
# The checked pivot certificates in block 20
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- Check the complete generator and pivot data for every chart in block 20. -/
theorem order128CheckedBlock20 (i : Fin order128CertificateBlock20.size) :
    order128CertificateBlock20[i.val]!.Checked := by
  apply Order128RootChart.checked_of_packed
  fin_cases i <;> decide +kernel

/-- info: 'Erdos1160.order128CheckedBlock20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order128CheckedBlock20

end Erdos1160
