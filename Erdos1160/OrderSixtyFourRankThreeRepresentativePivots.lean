module

public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock00
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock01
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock02
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock03
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock04
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock05
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock07
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock21
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock22
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock23
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock24
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock25
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock26
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock27
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock29
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock30
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock39
public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderSixtyFourRankThreeRootIsomData

import Mathlib.Tactic.FinCases

/-!
# Checked pivots on the rank-three order-sixty-four representatives
-/

@[expose] public section

namespace Erdos1160

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
/-- The checked pivot blocks cover each representative of rank three. -/
theorem rankThree64PivotCertificates_checked (j : Fin 137) :
    (order128Certificate order64RankThreeRepresentativeIndices[j.val]!).Checked := by
  fin_cases j
  · exact order128CheckedBlock00 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock00 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock01 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock01 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock01 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock02 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock03 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock04 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock05 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock05 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock05 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock07 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock21 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock22 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock23 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock24 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock25 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock26 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock27 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock27 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock27 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock27 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock29 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock29 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock29 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock30 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock39 ⟨7, by decide +kernel⟩

end Erdos1160

/-- info: 'Erdos1160.rankThree64PivotCertificates_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankThree64PivotCertificates_checked
