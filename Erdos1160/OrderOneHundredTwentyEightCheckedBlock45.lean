module

public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock45
public import Erdos1160.OrderOneHundredTwentyEightPackedCertificateChecks

import Mathlib.Tactic.FinCases

/-!
# The checked pivot certificates in block 45
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- Check the complete generator and pivot data for every chart in block 45. -/
theorem order128CheckedBlock45 (i : Fin order128CertificateBlock45.size) :
    order128CertificateBlock45[i.val]!.Checked := by
  apply Order128RootChart.checked_of_packed
  fin_cases i <;> decide +kernel

/-- info: 'Erdos1160.order128CheckedBlock45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order128CheckedBlock45

end Erdos1160
