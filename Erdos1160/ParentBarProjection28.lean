module

public import Erdos1160.CentralChildBarProjection
public import Erdos1160.ParentBarData28
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock16
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos1160.CentralChild

def parentBarProjection28 : SlotProjection where
  masks := #[1064, 1219, 784, 1027, 40, 195, 272, 3, 8, 528, 8, 16, 8, 225, 784, 1028, 8, 225, 272, 4, 1228, 1189, 1552, 129, 204, 165, 1040, 129, 1056, 1089, 1792, 129, 32, 65, 1280, 129, 8, 10, 1536, 202, 8, 10, 1024, 202, 8, 104, 768, 1192, 8, 104, 256, 168, 1220, 239, 512, 203, 196, 239, 0, 203, 8, 225, 784, 1029, 8, 225, 272, 5, 1228, 1188, 1552, 129, 204, 164, 1040, 129, 1064, 1218, 784, 1026, 40, 194, 272, 2, 1228, 1188, 1552, 128, 204, 164, 1040, 128, 1229, 768, 1065, 205, 256, 41, 1220, 1222, 512, 1030, 196, 198, 0, 6, 1056, 1089, 1792, 128, 32, 65, 1280, 128, 1220, 1222, 512, 1030, 196, 198, 0, 6, 8, 224, 784, 1028, 8, 224, 272, 4, 1188, 1552, 128, 164, 1040, 128, 1218, 784, 1026, 194, 272, 2, 8, 528, 8, 16, 768, 256, 512, 1025, 1, 768, 256, 512, 1024, 1064, 1218, 784, 1026, 40, 194, 272, 2, 8, 528, 8, 16, 8, 224, 784, 1028, 8, 224, 272, 4, 8, 528, 8, 16, 1056, 1088, 1792, 128, 32, 64, 1280, 128, 512, 1024, 768, 256, 512, 1024]
  selected := #[
    [0, 76, 154, 158, 163],
    [1, 77, 155, 159, 170, 180],
    [2, 78, 156, 160, 164, 179],
    [3, 79, 157, 180],
    [4, 80, 158, 163],
    [5, 40, 59, 95, 105, 118, 126, 159, 170],
    [6, 82, 160, 164],
    [7, 83],
    [8, 10, 126, 169],
    [9, 143, 162, 173],
    [10, 126, 169],
    [11, 145, 164],
    [12, 16, 144, 163],
    [13, 61, 166, 170, 180],
    [14, 124, 167, 171],
    [15, 125, 168],
    [16, 144, 163],
    [17, 65, 170],
    [18, 128, 171],
    [19, 129],
    [20, 68, 84, 88, 118, 121, 126, 141, 159, 169, 170],
    [21, 69, 85, 130, 133, 170],
    [22, 70, 86, 131, 134],
    [23, 71, 87, 132, 135, 141, 180],
    [24, 72, 88, 118, 121, 126, 141, 159, 169, 170],
    [25, 73, 89, 133, 170],
    [26, 74, 90, 134],
    [27, 75, 91, 135, 141],
    [28, 106, 174],
    [29, 107, 111],
    [30, 108, 176, 178],
    [31, 177, 180],
    [32, 110],
    [33, 111],
    [34, 112, 178],
    [35],
    [36, 40, 126, 169],
    [37, 41, 88, 118, 119, 121, 139, 141, 169],
    [38, 42, 134, 164],
    [39, 43, 88, 118, 159, 169, 170],
    [40, 126, 169],
    [41, 88, 118, 119, 121, 139, 141, 169],
    [42, 134, 164],
    [43, 88, 118, 159, 169, 170],
    [44, 48, 144, 163],
    [45, 49, 158, 163],
    [46, 50, 171],
    [47, 51, 158, 163],
    [48, 144, 163],
    [49, 158, 163],
    [50, 171],
    [51, 158, 163],
    [52, 98, 114, 118, 121, 126, 141, 159, 170],
    [53, 94, 99, 115, 119, 126, 139, 154, 158, 159, 163, 170],
    [54, 100, 116, 120],
    [55, 92, 95, 101, 117, 118, 153, 159, 169, 170],
    [56, 102, 118, 121, 126, 141, 159, 170],
    [57, 97, 103, 119, 126, 139, 158, 159, 163, 170],
    [58],
    [59, 95, 105, 118, 159, 169, 170],
    [60, 64, 163],
    [61, 166, 170, 180],
    [62, 167, 171],
    [63, 168],
    [64, 163],
    [65, 170],
    [66, 171],
    [67],
    [68, 84, 88, 118, 121, 126, 141, 159, 169, 170],
    [69, 85, 130, 133, 170],
    [70, 86, 131, 134],
    [71, 87, 132, 135, 141, 180],
    [72, 88, 118, 121, 126, 141, 159, 169, 170],
    [73, 89, 133, 170],
    [74, 90, 134],
    [75, 91, 135, 141],
    [76, 154, 158, 163],
    [77, 155, 159, 170, 180],
    [78, 156, 160, 164, 179],
    [79, 157, 180],
    [80, 158, 163],
    [81, 159, 170],
    [82, 160, 164],
    [83],
    [84, 88, 118, 121, 126, 141, 159, 169, 170],
    [85, 130, 133, 170],
    [86, 131, 134],
    [87, 132, 135, 141, 180],
    [88, 118, 121, 126, 141, 159, 169, 170],
    [89, 133, 170],
    [90, 134],
    [91, 135, 141],
    [92, 95, 118, 121, 126, 141, 153, 159, 169, 170],
    [93, 150, 181],
    [94, 154, 158, 163],
    [95, 118, 121, 126, 141, 159, 169, 170],
    [96, 151],
    [97, 158, 163],
    [98, 114, 118, 121, 126, 141, 159, 170],
    [99, 115, 119, 126, 139, 159, 170],
    [100, 116, 120],
    [101, 117, 121, 126, 141],
    [102, 118, 121, 126, 141, 159, 170],
    [103, 119, 126, 139, 159, 170],
    [104],
    [105, 121, 126, 141],
    [106, 174],
    [107, 111],
    [108, 176, 178],
    [109, 177, 180],
    [110],
    [111],
    [112, 178],
    [113],
    [114, 118, 121, 126, 141, 159, 170],
    [115, 119, 126, 139, 159, 170],
    [116, 120],
    [117, 121, 126, 141],
    [118, 121, 126, 141, 159, 170],
    [119, 126, 139, 159, 170],
    [120],
    [121, 126, 141],
    [122, 126, 169],
    [123, 166, 170, 180],
    [124, 167, 171],
    [125, 168],
    [126, 169],
    [127, 170],
    [128, 171],
    [129],
    [130, 133, 170],
    [131, 134],
    [132, 135, 141, 180],
    [133, 170],
    [134],
    [135, 141],
    [136, 155, 159, 170, 180],
    [137, 156, 160, 164, 179],
    [138, 157, 180],
    [139, 159, 170],
    [140, 160, 164],
    [141],
    [142, 144, 163],
    [143, 162, 173],
    [144, 163],
    [145, 164],
    [146, 181],
    [147],
    [148, 152, 179],
    [149, 153, 180],
    [],
    [150, 181],
    [151],
    [152, 179],
    [153, 180],
    [154, 158, 163],
    [155, 159, 170, 180],
    [156, 160, 164, 179],
    [157, 180],
    [158, 163],
    [159, 170],
    [160, 164],
    [],
    [161, 163],
    [162, 173],
    [163],
    [164],
    [165, 169],
    [166, 170, 180],
    [167, 171],
    [168],
    [169],
    [170],
    [171],
    [],
    [172],
    [173],
    [],
    [],
    [174],
    [175, 178],
    [176, 178],
    [177, 180],
    [],
    [],
    [178],
    [],
    [179],
    [180],
    [181],
    [],
    [],
    []]

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

private theorem terms00 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 0 = true := by decide +kernel

private theorem terms01 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 1 = true := by decide +kernel

private theorem terms02 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 2 = true := by decide +kernel

private theorem terms03 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 3 = true := by decide +kernel

private theorem terms04 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 4 = true := by decide +kernel

private theorem terms05 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 5 = true := by decide +kernel

private theorem terms06 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 6 = true := by decide +kernel

private theorem terms07 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 7 = true := by decide +kernel

private theorem terms08 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 8 = true := by decide +kernel

private theorem terms09 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 9 = true := by decide +kernel

private theorem terms10 : parentBarData28.checkTermBlock parentBarProjection28 order128CertificateChart0366 10 = true := by decide +kernel

theorem parentBarProjected28 :
    parentBarData28.Projected parentBarProjection28 order128CertificateChart0366 := by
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
