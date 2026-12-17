module

public import Erdos1160.ParentBarData57

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData57.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData57.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData57.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData57.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData57.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData57.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData57.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData57.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData57.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData57.Checked 9 := by decide +kernel

theorem parentBarChecked57 (i : Fin 10) : parentBarData57.Checked i.val := by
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

end Erdos1160.CentralChild
