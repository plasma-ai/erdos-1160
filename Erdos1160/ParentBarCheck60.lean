module

public import Erdos1160.ParentBarData60

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData60.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData60.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData60.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData60.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData60.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData60.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData60.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData60.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData60.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData60.Checked 9 := by decide +kernel

theorem parentBarChecked60 (i : Fin 10) : parentBarData60.Checked i.val := by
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
