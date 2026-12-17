module

public import Erdos1160.ParentBarData19

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData19.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData19.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData19.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData19.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData19.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData19.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData19.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData19.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData19.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData19.Checked 9 := by decide +kernel

private theorem checkCycle10 : parentBarData19.Checked 10 := by decide +kernel

private theorem checkCycle11 : parentBarData19.Checked 11 := by decide +kernel

private theorem checkCycle12 : parentBarData19.Checked 12 := by decide +kernel

private theorem checkCycle13 : parentBarData19.Checked 13 := by decide +kernel

private theorem checkCycle14 : parentBarData19.Checked 14 := by decide +kernel

theorem parentBarChecked19 (i : Fin 15) : parentBarData19.Checked i.val := by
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
