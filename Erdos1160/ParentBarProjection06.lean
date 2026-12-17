module

public import Erdos1160.CentralChildBarProjection
public import Erdos1160.ParentBarData06
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock15
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos1160.CentralChild

def parentBarProjection06 : SlotProjection where
  masks := #[1222, 1808, 66, 198, 1296, 66, 8, 1094, 528, 1062, 8, 70, 16, 38, 8, 1126, 784, 1030, 8, 102, 272, 6, 128, 528, 1124, 128, 16, 100, 8, 35, 1792, 167, 8, 35, 1280, 167, 8, 1253, 1536, 1025, 8, 229, 1024, 1, 8, 3, 768, 231, 8, 3, 256, 231, 8, 131, 512, 103, 8, 131, 0, 103, 8, 198, 1808, 166, 8, 198, 1296, 166, 70, 1552, 66, 70, 1040, 66, 128, 784, 1028, 128, 272, 4, 1254, 1552, 2, 230, 1040, 2, 8, 1125, 768, 1249, 8, 101, 256, 225, 8, 163, 1536, 39, 8, 163, 1024, 39, 8, 1125, 768, 1249, 8, 101, 256, 225, 8, 1253, 1536, 1025, 8, 229, 1024, 1, 8, 1126, 784, 1030, 8, 102, 272, 6, 1254, 1552, 2, 230, 1040, 2, 128, 784, 228, 128, 272, 228, 8, 528, 8, 16, 128, 768, 1248, 128, 256, 224, 1184, 512, 1088, 160, 64, 128, 768, 1248, 128, 256, 224, 512, 1024, 128, 784, 1028, 128, 272, 4, 8, 528, 8, 16, 8, 784, 8, 272, 8, 528, 8, 16, 1056, 1792, 64, 32, 1280, 64, 512, 1024, 128, 768, 128, 256, 512, 1024]
  selected := #[
    [0, 128, 135, 145, 156, 174, 177],
    [1, 4, 129],
    [2, 176, 179],
    [3, 128, 135, 145, 156],
    [4, 129],
    [5],
    [6, 10, 121, 170],
    [7, 122, 128, 135, 143, 145, 156, 174, 177],
    [8, 137, 165, 173],
    [9, 124, 128, 135, 174, 177],
    [10, 121, 170],
    [11, 122, 128, 135, 143, 145, 156],
    [12, 139, 167],
    [13, 124, 128, 135],
    [14, 18, 138, 166],
    [15, 118, 122, 128, 135, 143, 145, 156],
    [16, 119, 169, 171],
    [17, 120, 124, 128, 135],
    [18, 138, 166],
    [19, 122, 128, 135, 143, 145, 156],
    [20, 123, 171],
    [21, 124, 128, 135],
    [22, 25, 133, 162],
    [23, 26, 134, 163, 167],
    [24, 27, 135, 145, 156],
    [25, 133, 162],
    [26, 134, 163, 167],
    [27, 135, 145, 156],
    [28, 32, 40, 56, 98, 114],
    [29, 41, 61, 68, 80, 115, 125, 146, 153, 156, 159, 162, 176],
    [30, 34, 42, 116, 167, 172],
    [31, 43, 63, 120, 124, 128, 135, 146, 153, 156, 176],
    [32, 40, 56, 98, 114],
    [33, 41, 65, 71, 83, 115, 149, 156, 162],
    [34, 42, 116, 167, 172],
    [35, 43, 67, 124, 128, 135, 149, 156],
    [36, 40, 56, 98, 114],
    [37, 111, 115, 128, 135, 145, 156, 179],
    [38, 112, 116, 167, 172, 178],
    [39, 113, 179],
    [40, 56, 98, 114],
    [41, 115, 128, 135, 145, 156],
    [42, 116, 167, 172],
    [43],
    [44, 48, 56, 98, 114],
    [45, 49, 57, 93, 109, 115, 122, 143],
    [46, 88, 104, 108, 139, 157, 167, 171, 178],
    [47, 51, 59, 85, 91, 107, 115, 128, 135, 145, 156, 162],
    [48, 56, 98, 114],
    [49, 57, 93, 109, 115, 122, 143],
    [50, 92, 108, 139, 167, 171],
    [51, 59, 85, 91, 107, 115, 128, 135, 145, 156, 162],
    [52, 56, 98, 114],
    [53, 57, 93, 109, 115, 122, 143],
    [54, 58],
    [55, 59, 85, 91, 107, 115, 128, 135, 145, 156, 162],
    [56, 98, 114],
    [57, 93, 109, 115, 122, 143],
    [58],
    [59, 85, 91, 107, 115, 128, 135, 145, 156, 162],
    [60, 64, 166],
    [61, 68, 80, 125, 128, 135, 145, 146, 153, 159, 162, 176],
    [62, 66, 167, 177],
    [63, 120, 124, 128, 135, 146, 153, 156, 176],
    [64, 166],
    [65, 71, 83, 128, 135, 145, 149, 162],
    [66, 167, 177],
    [67, 124, 128, 135, 149, 156],
    [68, 80, 125, 128, 135, 145, 146, 153, 176],
    [69, 81, 126, 129],
    [70, 82, 127, 150, 179],
    [71, 83, 128, 135, 145, 149],
    [72, 84, 129],
    [73, 85, 150],
    [74, 77, 162],
    [75, 160, 163, 167, 178],
    [76, 161],
    [77, 162],
    [78, 163, 167],
    [79],
    [80, 125, 128, 135, 145, 156],
    [81, 126, 129],
    [82, 127, 179],
    [83, 128, 135, 145, 156],
    [84, 129],
    [85],
    [86, 90, 98, 114],
    [87, 103, 107, 115, 128, 135, 145, 156, 162, 179],
    [88, 104, 108, 139, 157, 167, 171, 178],
    [89, 105, 109, 115, 128, 135, 145, 156, 179],
    [90, 98, 114],
    [91, 107, 115, 128, 135, 145, 156, 162],
    [92, 108, 139, 167, 171],
    [93, 109, 115, 128, 135, 145, 156],
    [94, 98, 114],
    [95, 99, 115, 122, 143, 179],
    [96, 112, 116, 167, 172, 178],
    [97, 101, 124, 128, 135, 179],
    [98, 114],
    [99, 115, 122, 143],
    [100, 116, 167, 172],
    [101, 124, 128, 135],
    [102, 106, 114],
    [103, 107, 115, 128, 135, 145, 156, 162, 179],
    [104, 108, 139, 157, 167, 171, 178],
    [105, 109, 115, 128, 135, 145, 156, 179],
    [106, 114],
    [107, 115, 128, 135, 145, 156, 162],
    [108, 139, 167, 171],
    [109, 115, 128, 135, 145, 156],
    [110, 114],
    [111, 115, 128, 135, 145, 156, 179],
    [112, 116, 167, 172, 178],
    [113, 179],
    [114],
    [115, 128, 135, 145, 156],
    [116, 167, 172],
    [],
    [117, 121, 170],
    [118, 122, 128, 135, 143, 145, 156],
    [119, 169, 171],
    [120, 124, 128, 135],
    [121, 170],
    [122, 128, 135, 143, 145, 156],
    [123, 171],
    [124, 128, 135],
    [125, 128, 135, 145, 156],
    [126, 129],
    [127, 179],
    [128, 135, 145, 156],
    [129],
    [],
    [130, 133, 162],
    [131, 160, 163, 167, 178],
    [132, 135, 145, 156],
    [133, 162],
    [134, 163, 167],
    [135, 145, 156],
    [136, 138, 166],
    [137, 165, 173],
    [138, 166],
    [139, 167],
    [140, 143],
    [141, 181],
    [142, 153, 156, 179],
    [143],
    [144],
    [145, 156],
    [146, 153, 156, 176],
    [147, 157, 178],
    [148, 150, 158, 179],
    [149, 156],
    [150],
    [151, 154],
    [152, 181],
    [153, 156, 179],
    [154],
    [155],
    [156],
    [157, 178],
    [158, 179],
    [159, 162],
    [160, 163, 167, 178],
    [161],
    [162],
    [163, 167],
    [],
    [164, 166],
    [165, 173],
    [166],
    [167],
    [168, 170],
    [169, 171],
    [170],
    [171],
    [172],
    [173],
    [],
    [],
    [174, 177],
    [175, 177],
    [176, 179],
    [],
    [177],
    [],
    [178],
    [179],
    [180],
    [181],
    [],
    [],
    [],
    []]

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

private theorem terms00 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 0 = true := by decide +kernel

private theorem terms01 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 1 = true := by decide +kernel

private theorem terms02 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 2 = true := by decide +kernel

private theorem terms03 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 3 = true := by decide +kernel

private theorem terms04 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 4 = true := by decide +kernel

private theorem terms05 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 5 = true := by decide +kernel

private theorem terms06 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 6 = true := by decide +kernel

private theorem terms07 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 7 = true := by decide +kernel

private theorem terms08 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 8 = true := by decide +kernel

private theorem terms09 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 9 = true := by decide +kernel

private theorem terms10 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 10 = true := by decide +kernel

private theorem terms11 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 11 = true := by decide +kernel

private theorem terms12 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 12 = true := by decide +kernel

private theorem terms13 : parentBarData06.checkTermBlock parentBarProjection06 order128CertificateChart0344 13 = true := by decide +kernel

theorem parentBarProjected06 :
    parentBarData06.Projected parentBarProjection06 order128CertificateChart0344 := by
  apply BarPacket.projected_of_blocks
  · decide +kernel
  · decide +kernel
  intro b
  change Fin 14 at b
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
  · exact terms11
  · exact terms12
  · exact terms13

end Erdos1160.CentralChild
