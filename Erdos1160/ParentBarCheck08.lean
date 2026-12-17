module

public import Erdos1160.ParentBarData08

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData08.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData08.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData08.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData08.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData08.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData08.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData08.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData08.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData08.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData08.Checked 9 := by decide +kernel

private theorem checkCycle10 : parentBarData08.Checked 10 := by decide +kernel

private theorem checkCycle11 : parentBarData08.Checked 11 := by decide +kernel

private theorem checkCycle12 : parentBarData08.Checked 12 := by decide +kernel

private theorem checkCycle13 : parentBarData08.Checked 13 := by decide +kernel

private theorem checkCycle14 : parentBarData08.Checked 14 := by decide +kernel

theorem parentBarChecked08 (i : Fin 15) : parentBarData08.Checked i.val := by
  fin_cases i
  · exact checkCycle00
  · exact checkCycle01
  · exact checkCycle02
  · exact checkCycle03
  · exact checkCycle04
  · exact checkCycle05
  · exact checkCycle06
  · exact checkCycle07
  · exact checkCycle08
  · exact checkCycle09
  · exact checkCycle10
  · exact checkCycle11
  · exact checkCycle12
  · exact checkCycle13
  · exact checkCycle14

end Erdos1160.CentralChild
