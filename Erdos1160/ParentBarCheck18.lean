module

public import Erdos1160.ParentBarData18

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData18.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData18.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData18.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData18.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData18.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData18.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData18.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData18.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData18.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData18.Checked 9 := by decide +kernel

private theorem checkCycle10 : parentBarData18.Checked 10 := by decide +kernel

private theorem checkCycle11 : parentBarData18.Checked 11 := by decide +kernel

private theorem checkCycle12 : parentBarData18.Checked 12 := by decide +kernel

private theorem checkCycle13 : parentBarData18.Checked 13 := by decide +kernel

private theorem checkCycle14 : parentBarData18.Checked 14 := by decide +kernel

theorem parentBarChecked18 (i : Fin 15) : parentBarData18.Checked i.val := by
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
