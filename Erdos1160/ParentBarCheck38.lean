module

public import Erdos1160.ParentBarData38

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData38.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData38.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData38.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData38.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData38.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData38.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData38.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData38.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData38.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData38.Checked 9 := by decide +kernel

theorem parentBarChecked38 (i : Fin 10) : parentBarData38.Checked i.val := by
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
