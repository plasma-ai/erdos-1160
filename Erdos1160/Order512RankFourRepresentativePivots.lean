module

public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock15
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock16
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock17
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock18
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock19
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock20
public import Erdos1160.OrderSixtyFourRankFourRootIsomData
public import Erdos1160.OrderOneHundredTwentyEightCertificates

import Mathlib.Tactic.FinCases

/-!
# Pivot checks on the rank-four representatives
-/

@[expose] public section

namespace Erdos1160

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
/-- The checked pivot blocks cover each representative of rank four. -/
theorem rankFour64RepresentativePivots_checked (j : Fin 68) :
    (order128Certificate order64RankFourRepresentativeIndices[j.val]!).Checked := by
  fin_cases j
  · exact order128CheckedBlock15 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock15 ⟨21, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨15, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨16, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock16 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨0, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨13, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨14, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨19, by decide +kernel⟩
  · exact order128CheckedBlock17 ⟨20, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨2, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨3, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨6, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock18 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨1, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨4, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨5, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨9, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨12, by decide +kernel⟩
  · exact order128CheckedBlock19 ⟨18, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨7, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨8, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨10, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨11, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨17, by decide +kernel⟩
  · exact order128CheckedBlock20 ⟨19, by decide +kernel⟩

end Erdos1160

/-- info: 'Erdos1160.rankFour64RepresentativePivots_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFour64RepresentativePivots_checked
