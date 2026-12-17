module

public import Erdos1160.CentralChildBarProjection
public import Erdos1160.ParentBarData25
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock16
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos1160.CentralChild

def parentBarProjection25 : SlotProjection where
  masks := #[8, 470, 4, 950, 8, 338, 5, 306, 398, 214, 1, 576, 298, 82, 516, 64, 444, 256, 128, 514, 312, 256, 129, 2, 13, 500, 1, 866, 8, 368, 4, 354, 385, 1, 864, 256, 128, 352, 390, 256, 160, 737, 290, 288, 161, 64, 436, 385, 1, 864, 304, 256, 128, 352, 5, 129, 1, 673, 0, 156, 256, 128, 1014, 24, 256, 129, 370, 13, 1, 866, 8, 4, 354, 8, 244, 4, 514, 8, 112, 5, 2, 13, 1, 512, 8, 4, 148, 1, 576, 16, 32, 640, 64, 5, 129, 1, 512, 0, 385, 1, 512, 256, 128, 5, 129, 1, 512, 0, 8, 850, 132, 818, 8, 338, 132, 306, 810, 594, 516, 64, 298, 82, 64, 312, 256, 132, 514, 312, 256, 132, 2, 8, 368, 4, 866, 8, 368, 354, 256, 128, 864, 256, 352, 802, 800, 576, 290, 288, 64, 304, 256, 128, 864, 304, 256, 352, 512, 536, 256, 132, 882, 24, 256, 132, 370, 8, 4, 866, 8, 354, 8, 112, 132, 514, 8, 112, 132, 2, 8, 4, 8, 528, 544, 640, 64, 16, 32, 64, 512, 256, 128, 256, 512]
  selected := #[
    [0, 4, 107, 111, 173],
    [1, 74, 128, 145, 147, 162, 165, 168, 174],
    [2, 75],
    [3, 46, 76, 86, 133, 141, 146, 165, 166, 168, 179],
    [4, 107, 111, 173],
    [5, 108, 112, 145, 147, 168, 174],
    [6, 79, 104, 171, 175],
    [7, 110, 114, 152, 174],
    [8, 38, 107, 111, 113, 145, 147, 168, 173, 175],
    [9, 25, 74, 123, 127, 128, 145, 147, 161, 162, 165, 168, 174],
    [10, 82],
    [11, 27, 69, 83, 145, 147],
    [12, 28, 42, 72, 130, 134, 147, 166, 167, 168],
    [13, 116, 120, 135, 141, 145, 147, 154, 168],
    [14, 117],
    [15, 147],
    [16, 46, 86, 130, 134, 146, 154, 165, 167, 179],
    [17, 21, 123, 127, 161],
    [18, 61],
    [19, 25, 62, 74, 86, 123, 127, 128, 161, 162, 166, 168, 174, 179],
    [20, 28, 50, 130, 134, 148, 152, 167, 174],
    [21, 123, 127, 161],
    [22, 65, 93, 103, 158, 162, 165],
    [23, 125, 129, 135, 141, 154, 163, 168],
    [24, 67, 81, 84, 103, 176],
    [25, 74, 123, 127, 128, 161, 162, 165, 174],
    [26, 68, 82],
    [27, 69, 83, 168],
    [28, 130, 134, 167],
    [29, 37, 53, 89, 151, 154, 177],
    [30, 132, 165],
    [31, 72, 166, 168],
    [32, 98, 101, 104, 182],
    [33, 99],
    [34, 49, 154, 155, 181],
    [35, 137, 140],
    [36, 138],
    [37, 53, 151, 154],
    [38, 113, 145, 147, 168, 175],
    [39, 137, 140],
    [40, 138],
    [41, 98, 101, 104, 139, 151, 154, 181, 182],
    [42, 72, 147, 166, 168],
    [43, 53, 92, 147, 151, 154],
    [44, 57, 87, 91, 96, 99, 105, 106, 140, 141, 154, 179, 180, 181],
    [45, 58, 147],
    [46, 86, 146, 154, 165, 179],
    [47, 98, 101, 104, 182],
    [48, 99],
    [49, 154, 155, 181],
    [50, 148, 152, 174],
    [51, 149, 153],
    [52, 150],
    [53, 151, 154],
    [54, 93, 103],
    [55, 94, 104],
    [56, 95],
    [57, 87, 91, 99, 140, 141, 154, 179, 180, 181],
    [58],
    [59, 86, 164, 165, 167, 179],
    [60, 64, 157, 161],
    [61],
    [62, 86, 165, 166, 168, 179],
    [63, 156, 160, 167],
    [64, 157, 161],
    [65, 93, 103, 158, 162, 165],
    [66, 159, 163, 168],
    [67, 81, 84, 103, 176],
    [68, 82],
    [69, 83, 168],
    [70, 164, 167],
    [71, 165],
    [72, 166, 168],
    [73, 77, 169, 173],
    [74, 128, 162, 165, 174],
    [75],
    [76, 133, 141, 154, 166, 168],
    [77, 169, 173],
    [78, 170, 174],
    [79, 104, 171, 175],
    [80, 172],
    [81, 84, 103, 176],
    [82],
    [83],
    [84, 176],
    [85],
    [86, 165, 179],
    [87, 99],
    [88, 181],
    [89, 177],
    [90, 91, 138, 178],
    [91, 179],
    [92, 147],
    [93, 103],
    [94, 104],
    [95],
    [96, 105, 106],
    [97],
    [98, 101, 104, 182],
    [99],
    [100],
    [101, 182],
    [102],
    [103],
    [104],
    [],
    [105, 106],
    [106],
    [107, 111, 173],
    [108, 112, 145, 147, 168, 174],
    [109, 113, 175],
    [110, 114, 152, 174],
    [111, 173],
    [112, 145, 147, 168, 174],
    [113, 175],
    [114, 152, 174],
    [115, 130, 134, 142, 147, 166, 167, 168],
    [116, 120, 135, 141, 145, 147, 154, 168],
    [117],
    [118, 147],
    [119, 134, 145, 147, 167, 168],
    [120, 135, 141, 145, 147, 154, 168],
    [121, 147],
    [122, 134, 148, 152, 167, 174, 181],
    [123, 127, 161],
    [124, 128, 162, 165],
    [125, 129, 135, 141, 154, 163, 168],
    [126, 134, 152, 167, 174],
    [127, 161],
    [128, 162, 165],
    [129, 135, 141, 154, 163, 168],
    [130, 134, 167],
    [131, 139, 151, 154, 177, 181],
    [132, 165],
    [133, 166, 168],
    [134, 167],
    [135, 141, 154],
    [136, 168],
    [137, 140],
    [138],
    [139, 151, 154, 181],
    [140],
    [141, 154],
    [142, 147, 166, 168],
    [143, 151, 154, 180],
    [144, 147, 155, 181],
    [145, 147, 168],
    [146, 154],
    [147],
    [148, 152, 174, 181],
    [149, 153],
    [150],
    [151, 154, 181],
    [152, 174],
    [153],
    [154],
    [155, 181],
    [156, 160, 167],
    [157, 161],
    [158, 162, 165],
    [159, 163, 168],
    [160, 167],
    [161],
    [162, 165],
    [163, 168],
    [164, 167],
    [165],
    [166, 168],
    [167],
    [168],
    [169, 173],
    [170, 174, 181],
    [171, 175],
    [172],
    [173],
    [174],
    [175],
    [],
    [176],
    [],
    [],
    [177],
    [178, 179],
    [179],
    [180, 181],
    [],
    [],
    [],
    [181],
    [182],
    [],
    [],
    []]

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

private theorem terms00 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 0 = true := by decide +kernel

private theorem terms01 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 1 = true := by decide +kernel

private theorem terms02 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 2 = true := by decide +kernel

private theorem terms03 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 3 = true := by decide +kernel

private theorem terms04 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 4 = true := by decide +kernel

private theorem terms05 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 5 = true := by decide +kernel

private theorem terms06 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 6 = true := by decide +kernel

private theorem terms07 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 7 = true := by decide +kernel

private theorem terms08 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 8 = true := by decide +kernel

private theorem terms09 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 9 = true := by decide +kernel

private theorem terms10 : parentBarData25.checkTermBlock parentBarProjection25 order128CertificateChart0363 10 = true := by decide +kernel

theorem parentBarProjected25 :
    parentBarData25.Projected parentBarProjection25 order128CertificateChart0363 := by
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
