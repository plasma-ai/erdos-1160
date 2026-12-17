module

public import Erdos1160.ParentBarData25

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData25.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData25.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData25.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData25.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData25.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData25.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData25.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData25.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData25.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData25.Checked 9 := by decide +kernel

private theorem checkCycle10 : parentBarData25.Checked 10 := by decide +kernel

private theorem checkCycle11 : parentBarData25.Checked 11 := by decide +kernel

private theorem checkCycle12 : parentBarData25.Checked 12 := by decide +kernel

private theorem checkCycle13 : parentBarData25.Checked 13 := by decide +kernel

private theorem checkCycle14 : parentBarData25.Checked 14 := by decide +kernel

private theorem checkCycle15 : parentBarData25.Checked 15 := by decide +kernel

private theorem checkCycle16 : parentBarData25.Checked 16 := by decide +kernel

private theorem checkCycle17 : parentBarData25.Checked 17 := by decide +kernel

private theorem checkCycle18 : parentBarData25.Checked 18 := by decide +kernel

private theorem checkCycle19 : parentBarData25.Checked 19 := by decide +kernel

theorem parentBarChecked25 (i : Fin 20) : parentBarData25.Checked i.val := by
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
  · exact checkCycle15
  · exact checkCycle16
  · exact checkCycle17
  · exact checkCycle18
  · exact checkCycle19

end Erdos1160.CentralChild
