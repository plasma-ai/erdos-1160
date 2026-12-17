module

public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock02
public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks

import Mathlib.Tactic.FinCases

/-!
# The checked pivot certificates in block 2
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- Check the complete generator and pivot data for every chart in block 2. -/
theorem order128CheckedBlock02 (i : Fin order128CertificateBlock02.size) :
    order128CertificateBlock02[i.val]!.Checked := by
  fin_cases i <;> decide +kernel

/-- info: 'Erdos1160.order128CheckedBlock02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order128CheckedBlock02

end Erdos1160
