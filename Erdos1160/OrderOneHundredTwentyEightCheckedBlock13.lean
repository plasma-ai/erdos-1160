module

public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock13
public import Erdos1160.OrderOneHundredTwentyEightPackedCertificateChecks

import Mathlib.Tactic.FinCases

/-!
# The checked pivot certificates in block 13
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- Check the complete generator and pivot data for every chart in block 13. -/
theorem order128CheckedBlock13 (i : Fin order128CertificateBlock13.size) :
    order128CertificateBlock13[i.val]!.Checked := by
  apply Order128RootChart.checked_of_packed
  fin_cases i <;> decide +kernel

/-- info: 'Erdos1160.order128CheckedBlock13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order128CheckedBlock13

end Erdos1160
