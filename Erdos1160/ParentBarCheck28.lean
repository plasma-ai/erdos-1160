module

public import Erdos1160.ParentBarData28

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem checkCycle00 : parentBarData28.Checked 0 := by decide +kernel

private theorem checkCycle01 : parentBarData28.Checked 1 := by decide +kernel

private theorem checkCycle02 : parentBarData28.Checked 2 := by decide +kernel

private theorem checkCycle03 : parentBarData28.Checked 3 := by decide +kernel

private theorem checkCycle04 : parentBarData28.Checked 4 := by decide +kernel

private theorem checkCycle05 : parentBarData28.Checked 5 := by decide +kernel

private theorem checkCycle06 : parentBarData28.Checked 6 := by decide +kernel

private theorem checkCycle07 : parentBarData28.Checked 7 := by decide +kernel

private theorem checkCycle08 : parentBarData28.Checked 8 := by decide +kernel

private theorem checkCycle09 : parentBarData28.Checked 9 := by decide +kernel

private theorem checkCycle10 : parentBarData28.Checked 10 := by decide +kernel

private theorem checkCycle11 : parentBarData28.Checked 11 := by decide +kernel

private theorem checkCycle12 : parentBarData28.Checked 12 := by decide +kernel

private theorem checkCycle13 : parentBarData28.Checked 13 := by decide +kernel

private theorem checkCycle14 : parentBarData28.Checked 14 := by decide +kernel

private theorem checkCycle15 : parentBarData28.Checked 15 := by decide +kernel

private theorem checkCycle16 : parentBarData28.Checked 16 := by decide +kernel

private theorem checkCycle17 : parentBarData28.Checked 17 := by decide +kernel

private theorem checkCycle18 : parentBarData28.Checked 18 := by decide +kernel

private theorem checkCycle19 : parentBarData28.Checked 19 := by decide +kernel

private theorem checkCycle20 : parentBarData28.Checked 20 := by decide +kernel

private theorem checkCycle21 : parentBarData28.Checked 21 := by decide +kernel

private theorem checkCycle22 : parentBarData28.Checked 22 := by decide +kernel

private theorem checkCycle23 : parentBarData28.Checked 23 := by decide +kernel

theorem parentBarChecked28 (i : Fin 24) : parentBarData28.Checked i.val := by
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
  · exact checkCycle20
  · exact checkCycle21
  · exact checkCycle22
  · exact checkCycle23

end Erdos1160.CentralChild
