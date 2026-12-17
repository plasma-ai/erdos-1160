module

public import Erdos1160.CentralChildBarProjection
public import Erdos1160.ParentBarData07
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock15
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos1160.CentralChild

def parentBarProjection07 : SlotProjection where
  masks := #[591, 64, 416, 603, 79, 64, 160, 91, 16, 288, 516, 16, 32, 4, 16, 19, 416, 4, 16, 19, 160, 4, 2, 64, 288, 8, 2, 64, 32, 8, 607, 525, 896, 65, 95, 13, 640, 65, 72, 64, 768, 76, 72, 64, 512, 76, 384, 128, 18, 64, 256, 12, 18, 64, 0, 12, 16, 928, 4, 16, 672, 4, 527, 64, 800, 27, 15, 64, 544, 27, 2, 64, 416, 520, 2, 64, 160, 8, 16, 83, 288, 516, 16, 83, 32, 4, 18, 64, 384, 524, 18, 64, 128, 12, 543, 589, 256, 513, 31, 77, 1, 18, 64, 384, 524, 18, 64, 128, 12, 256, 512, 16, 598, 416, 538, 16, 86, 160, 26, 88, 534, 800, 82, 88, 22, 544, 82, 2, 64, 416, 520, 2, 64, 160, 8, 16, 288, 516, 16, 32, 4, 64, 384, 524, 64, 128, 12, 256, 512, 18, 64, 384, 524, 18, 64, 128, 12, 256, 512, 2, 64, 416, 520, 2, 64, 160, 8, 16, 288, 516, 16, 32, 4, 16, 416, 520, 16, 160, 8, 16, 288, 16, 32, 896, 640, 256, 512, 64, 384, 64, 128, 256, 512]
  selected := #[
    [0, 8, 11, 30, 95, 99, 100, 109, 137, 145, 148, 152, 153, 155, 157, 168, 173, 180],
    [1, 5],
    [2, 72, 160, 163, 169, 179],
    [3, 13, 30, 95, 99, 100, 109, 139, 145, 148, 152, 153, 155, 157, 173, 180],
    [4, 11, 34, 99, 104, 137, 145, 152, 153, 155, 168, 173],
    [5],
    [6, 76, 163, 169],
    [7, 13, 34, 99, 104, 139, 145, 152, 153, 155, 173],
    [8, 11, 137, 168],
    [9, 135, 166, 176],
    [10, 136, 167],
    [11, 137, 168],
    [12, 138, 169],
    [13, 139],
    [14, 18, 137, 168],
    [15, 71, 75, 79, 83, 91, 93, 98, 147, 152, 153, 162, 173, 180],
    [16, 20, 47, 138, 169, 178, 180],
    [17, 21, 139],
    [18, 137, 168],
    [19, 69, 85, 98, 139, 145, 152, 155, 164, 173],
    [20, 47, 138, 169, 178, 180],
    [21, 139],
    [22, 26, 130],
    [23, 27, 131, 162],
    [24, 28, 132, 163, 169],
    [25, 29, 133, 164],
    [26, 130],
    [27, 131, 162],
    [28, 132, 163, 169],
    [29, 133, 164],
    [30, 95, 99, 100, 109, 145, 148, 152, 153, 155, 157, 173, 180],
    [31, 87, 91, 95, 99, 109, 145, 155, 157],
    [32, 36, 47, 157, 178],
    [33, 95, 99, 103, 109, 145, 151, 153, 157, 180],
    [34, 99, 104, 145, 152, 153, 155, 173],
    [35, 66, 82, 98, 137, 145, 152, 155, 168, 173],
    [36, 47, 157, 178],
    [37, 99, 107, 145, 153],
    [38, 42],
    [39, 43, 143],
    [40, 44, 144, 178],
    [41, 45, 145, 155],
    [42],
    [43, 143],
    [44, 144, 178],
    [45, 145, 155],
    [46, 47, 178, 180],
    [47, 178, 180],
    [48, 52, 152, 173],
    [49, 53, 153],
    [50, 54, 97, 147, 180],
    [51, 55, 155],
    [52, 152, 173],
    [53, 153],
    [54, 97, 147, 180],
    [55, 155],
    [56, 59, 168],
    [57, 60, 169, 178],
    [58, 61],
    [59, 168],
    [60, 169, 178],
    [61],
    [62, 78, 82, 94, 98, 109, 137, 145, 152, 155, 157, 168, 173],
    [63, 67, 162],
    [64, 68, 163, 169, 178],
    [65, 81, 94, 98, 109, 136, 145, 152, 155, 157, 167, 173],
    [66, 82, 98, 137, 145, 152, 155, 168, 173],
    [67, 162],
    [68, 163, 169, 178],
    [69, 85, 98, 139, 145, 152, 155, 173],
    [70, 158],
    [71, 75, 162],
    [72, 160, 163, 169, 179],
    [73, 161, 164, 180],
    [74],
    [75, 162],
    [76, 163, 169],
    [77, 164],
    [78, 82, 137, 168],
    [79, 83, 91, 93, 98, 147, 152, 153, 173, 180],
    [80, 135, 166, 176],
    [81, 136, 167],
    [82, 137, 168],
    [83, 91, 93, 98, 152, 153, 173],
    [84, 138, 169],
    [85, 139],
    [86, 148, 152, 173, 180],
    [87, 91, 153],
    [88, 150, 182],
    [89, 151, 155, 180],
    [90, 152, 173],
    [91, 153],
    [92, 154],
    [93, 155],
    [94, 98, 109, 145, 152, 155, 157, 173],
    [95, 99, 109, 145, 153, 155, 157],
    [96, 108, 146, 156, 179],
    [97, 109, 157],
    [98, 145, 152, 155, 173],
    [99, 145, 153, 155],
    [],
    [100, 148, 152, 173, 180],
    [101, 105],
    [102, 150, 182],
    [103, 151, 155, 180],
    [104, 152, 173],
    [105],
    [106, 154],
    [107, 155],
    [108, 146, 156, 179],
    [109, 147, 157, 180],
    [110, 114, 173],
    [111, 115, 125, 130, 153],
    [112, 171, 174],
    [113, 117, 152, 173],
    [114, 173],
    [115, 125, 130, 153],
    [116, 174],
    [117, 152, 173],
    [118, 122, 133, 162, 164],
    [119, 123, 152, 173],
    [120, 124],
    [121, 125, 130, 153],
    [122, 133, 162, 164],
    [123, 152, 173],
    [124],
    [125, 130, 153],
    [126, 158],
    [127, 131, 162],
    [128, 160, 163, 169, 179],
    [129, 161, 164, 180],
    [130],
    [131, 162],
    [132, 163, 169],
    [133, 164],
    [134, 137, 168],
    [135, 166, 176],
    [136, 167],
    [137, 168],
    [138, 169],
    [139],
    [140, 143],
    [141, 182],
    [142, 151, 155, 180],
    [143],
    [144],
    [145, 155],
    [146, 156, 179],
    [147, 157, 180],
    [148, 152, 173, 180],
    [149, 153],
    [150, 182],
    [151, 155, 180],
    [152, 173],
    [153],
    [154],
    [155],
    [156, 179],
    [157, 180],
    [158],
    [159, 162],
    [160, 163, 169, 179],
    [161, 164, 180],
    [],
    [162],
    [163, 169],
    [164],
    [165, 168],
    [166, 176],
    [167],
    [168],
    [169],
    [],
    [170, 173],
    [171, 174],
    [172],
    [173],
    [174],
    [],
    [175],
    [176],
    [],
    [],
    [177, 178],
    [178],
    [179],
    [180],
    [181],
    [182],
    [],
    [],
    [],
    []]

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

private theorem terms00 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 0 = true := by decide +kernel

private theorem terms01 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 1 = true := by decide +kernel

private theorem terms02 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 2 = true := by decide +kernel

private theorem terms03 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 3 = true := by decide +kernel

private theorem terms04 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 4 = true := by decide +kernel

private theorem terms05 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 5 = true := by decide +kernel

private theorem terms06 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 6 = true := by decide +kernel

private theorem terms07 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 7 = true := by decide +kernel

private theorem terms08 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 8 = true := by decide +kernel

private theorem terms09 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 9 = true := by decide +kernel

private theorem terms10 : parentBarData07.checkTermBlock parentBarProjection07 order128CertificateChart0345 10 = true := by decide +kernel

theorem parentBarProjected07 :
    parentBarData07.Projected parentBarProjection07 order128CertificateChart0345 := by
  apply BarPacket.projected_of_blocks
  · decide +kernel
  · decide +kernel
  intro b
  change Fin 11 at b
  fin_cases b
  · exact terms00
  · exact terms01
  · exact terms02
  · exact terms03
  · exact terms04
  · exact terms05
  · exact terms06
  · exact terms07
  · exact terms08
  · exact terms09
  · exact terms10

end Erdos1160.CentralChild
