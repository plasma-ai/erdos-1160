module

public import Erdos1160.FifteenCandidateOrders
public import Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenSupportSmallDivisors
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.SeedFourteenPrimeTransferEnvelope
import all Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def witnesses0_0 : List ℕ := [6827, 2, 20483, 569, 241, 10243, 6829, 197, 2927, 683, 661, 109, 23, 10247, 4099, 61]

private theorem subinterval0_0 {n : ℕ} (hl : 20481 ≤ n) (hu : n < 20497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20481 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [199, 277, 6833, 41, 83, 67, 101, 233, 1367, 10253, 20507, 1709, 20509, 293, 53, 641]

private theorem subinterval0_16 {n : ℕ} (hl : 20497 ≤ n) (hu : n < 20513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20497 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [281, 263, 373, 223, 977, 10259, 71, 0, 20521, 331, 6841, 733, 821, 311, 1579, 1283]

private theorem subinterval0_32 {n : ℕ} (hl : 20513 ≤ n) (hu : n < 20529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20513 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [2281, 2053, 419, 59, 20533, 10267, 5, 151, 1867, 163, 47, 79, 167, 10271, 20543, 107]

private theorem subinterval0_48 {n : ℕ} (hl : 20529 ≤ n) (hu : n < 20545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20529 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 20481 ≤ n) (hu : n < 20545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20497
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 20513
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 20529
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [587, 10273, 761, 467, 20549, 137, 20551, 367, 31, 239, 4111, 571, 337, 541, 89, 257]

private theorem subinterval1_0 {n : ℕ} (hl : 20545 ≤ n) (hu : n < 20561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20545 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [709, 149, 20563, 97, 457, 113, 157, 857, 307, 17, 6857, 139, 2939, 127, 823, 643]

private theorem subinterval1_16 {n : ℕ} (hl : 20561 ≤ n) (hu : n < 20577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20561 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [3, 10289, 1583, 0, 1871, 251, 2287, 83, 179, 73, 173, 5147, 6863, 71, 349, 0]

private theorem subinterval1_32 {n : ℕ} (hl : 20577 ≤ n) (hu : n < 20593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20577 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [20593, 1471, 1373, 271, 479, 3433, 20599, 103, 109, 10301, 1873, 17, 317, 10303, 6869, 23]

private theorem subinterval1_48 {n : ℕ} (hl : 20593 ≤ n) (hu : n < 20609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20593 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 20545 ≤ n) (hu : n < 20609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20561
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 20577
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 20593
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [557, 229, 20611, 5153, 6871, 937, 31, 859, 389, 61, 79, 1031, 1213, 491, 503, 1289]

private theorem subinterval2_0 {n : ℕ} (hl : 20609 ≤ n) (hu : n < 20625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20609 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [3, 10313, 20627, 191, 421, 2063, 13, 2579, 439, 181, 4127, 67, 2293, 607, 20639, 43]

private theorem subinterval2_16 {n : ℕ} (hl : 20625 ≤ n) (hu : n < 20641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20625 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [20641, 10321, 983, 397, 4129, 31, 1877, 89, 6883, 59, 193, 1721, 1087, 449, 17, 1291]

private theorem subinterval2_32 {n : ℕ} (hl : 20641 ≤ n) (hu : n < 20657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20641 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [227, 313, 283, 1033, 97, 10331, 20663, 0, 4133, 10333, 3, 5167, 1879, 53, 2953, 19]

private theorem subinterval2_48 {n : ℕ} (hl : 20657 ≤ n) (hu : n < 20673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20657 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 20609 ≤ n) (hu : n < 20673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20625
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 20641
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 20657
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [2297, 10337, 827, 1723, 31, 211, 113, 47, 20681, 383, 43, 5171, 197, 10343, 151, 431]

private theorem subinterval3_0 {n : ℕ} (hl : 20673 ≤ n) (hu : n < 20689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20673 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [1217, 2069, 19, 739, 20693, 3449, 4139, 199, 6899, 131, 2957, 23, 163, 941, 103, 647]

private theorem subinterval3_16 {n : ℕ} (hl : 20689 ≤ n) (hu : n < 20705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20689 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [101, 29, 20707, 167, 59, 109, 149, 863, 269, 10357, 1381, 5179, 20717, 1151, 20719, 37]

private theorem subinterval3_32 {n : ℕ} (hl : 20705 ≤ n) (hu : n < 20721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20705 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [6907, 797, 53, 157, 829, 241, 47, 2591, 1091, 691, 20731, 73, 6911, 1481, 29, 1]

private theorem subinterval3_48 {n : ℕ} (hl : 20721 ≤ n) (hu : n < 20737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20721 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 20673 ≤ n) (hu : n < 20737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20689
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 20705
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 20721
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [233, 10369, 223, 61, 2963, 3457, 20743, 2593, 461, 41, 20747, 0, 20749, 83, 6917, 1297]

private theorem subinterval4_0 {n : ℕ} (hl : 20737 ≤ n) (hu : n < 20753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20737 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [20753, 1153, 593, 5189, 37, 107, 20759, 173, 1597, 1483, 769, 179, 4153, 3461, 1093, 59]

private theorem subinterval4_16 {n : ℕ} (hl : 20753 ≤ n) (hu : n < 20769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20753 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [43, 67, 20771, 577, 20773, 47, 277, 53, 263, 3463, 1889, 1039, 2309, 10391, 2969, 433]

private theorem subinterval4_32 {n : ℕ} (hl : 20769 ≤ n) (hu : n < 20785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20769 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [4157, 547, 41, 5197, 20789, 2, 1223, 113, 239, 281, 4159, 1733, 2971, 10399, 2311, 0]

private theorem subinterval4_48 {n : ℕ} (hl : 20785 ≤ n) (hu : n < 20801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20785 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 20737 ≤ n) (hu : n < 20801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20753
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 20769
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 20785
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [61, 3467, 293, 743, 73, 103, 20807, 0, 20809, 2081, 991, 43, 1601, 3469, 181, 1301]

private theorem subinterval5_0 {n : ℕ} (hl : 20801 ≤ n) (hu : n < 20817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20801 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [257, 1487, 191, 347, 443, 359, 631, 137, 17, 89, 353, 127, 131, 2083, 563, 0]

private theorem subinterval5_16 {n : ℕ} (hl : 20817 ≤ n) (hu : n < 20833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20817 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [251, 947, 463, 5209, 311, 151, 229, 521, 6947, 613, 1097, 193, 379, 1489, 6949, 1303]

private theorem subinterval5_32 {n : ℕ} (hl : 20833 ≤ n) (hu : n < 20849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20833 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [20849, 139, 719, 401, 331, 10427, 97, 79, 20857, 10429, 409, 149, 907, 61, 673, 163]

private theorem subinterval5_48 {n : ℕ} (hl : 20849 ≤ n) (hu : n < 20865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20849 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 20801 ≤ n) (hu : n < 20865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20817
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 20833
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 20849
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [107, 10433, 271, 47, 509, 2087, 773, 2609, 20873, 71, 167, 307, 6959, 73, 20879, 0]

private theorem subinterval6_0 {n : ℕ} (hl : 20865 ≤ n) (hu : n < 20881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20865 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [157, 197, 6961, 227, 4177, 2, 20887, 373, 211, 2089, 1607, 1741, 1229, 337, 199, 653]

private theorem subinterval6_16 {n : ℕ} (hl : 20881 ≤ n) (hu : n < 20897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20881 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [20897, 43, 20899, 19, 6967, 1493, 20903, 67, 113, 10453, 101, 5227, 103, 41, 1901, 1307]

private theorem subinterval6_32 {n : ℕ} (hl : 20897 ≤ n) (hu : n < 20913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20897 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [6971, 10457, 89, 83, 1609, 10459, 367, 523, 20921, 317, 61, 5231, 31, 10463, 1231, 109]

private theorem subinterval6_48 {n : ℕ} (hl : 20913 ≤ n) (hu : n < 20929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20913 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 20865 ≤ n) (hu : n < 20929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20881
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 20897
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 20913
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [20929, 23, 6977, 5233, 173, 1163, 79, 2617, 997, 29, 20939, 349, 487, 283, 179, 0]

private theorem subinterval7_0 {n : ℕ} (hl : 20929 ≤ n) (hu : n < 20945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20929 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [71, 3491, 20947, 5237, 6983, 419, 73, 97, 911, 10477, 127, 31, 1103, 499, 20959, 131]

private theorem subinterval7_16 {n : ℕ} (hl : 20945 ≤ n) (hu : n < 20961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20945 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [137, 223, 20963, 1747, 599, 953, 241, 2621, 1613, 233, 313, 107, 6991, 10487, 839, 1]

private theorem subinterval7_32 {n : ℕ} (hl : 20961 ≤ n) (hu : n < 20977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20961 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [1907, 617, 37, 1049, 20981, 269, 20983, 61, 1399, 1499, 677, 53, 151, 2099, 6997, 41]

private theorem subinterval7_48 {n : ℕ} (hl : 20977 ≤ n) (hu : n < 20993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20977 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 20929 ≤ n) (hu : n < 20993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20945
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 20961
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 20977
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [2999, 3499, 19, 181, 2333, 10499, 83, 0, 21001, 10501, 7001, 89, 4201, 389, 3001, 101]

private theorem subinterval8_0 {n : ℕ} (hl : 20993 ≤ n) (hu : n < 21009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20993 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [149, 191, 21011, 103, 21013, 79, 467, 71, 21017, 113, 21019, 1051, 13, 457, 21023, 73]

private theorem subinterval8_16 {n : ℕ} (hl : 21009 ≤ n) (hu : n < 21025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21009 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [1, 10513, 163, 751, 1237, 701, 21031, 239, 41, 809, 601, 1753, 193, 157, 7013, 263]

private theorem subinterval8_32 {n : ℕ} (hl : 21025 ≤ n) (hu : n < 21041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21025 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [397, 167, 1913, 5261, 61, 619, 1619, 877, 97, 421, 2339, 277, 569, 29, 4211, 47]

private theorem subinterval8_48 {n : ℕ} (hl : 21041 ≤ n) (hu : n < 21057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21041 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 20993 ≤ n) (hu : n < 21057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21009
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 21025
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 21041
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [7019, 10529, 21059, 0, 21061, 10531, 59, 2633, 383, 3511, 21067, 229, 2341, 43, 1109, 439]

private theorem subinterval9_0 {n : ℕ} (hl : 21057 ≤ n) (hu : n < 21073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21057 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [1621, 257, 281, 479, 3011, 1171, 197, 31, 7027, 127, 727, 251, 4217, 811, 71, 659]

private theorem subinterval9_16 {n : ℕ} (hl : 21073 ≤ n) (hu : n < 21089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21073 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [21089, 19, 131, 5273, 89, 199, 4219, 293, 73, 137, 541, 211, 21101, 3517, 449, 1319]

private theorem subinterval9_32 {n : ℕ} (hl : 21089 ≤ n) (hu : n < 21105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21089 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [67, 173, 21107, 1759, 101, 2111, 227, 29, 491, 23, 103, 5279, 7039, 10559, 431, 0]

private theorem subinterval9_48 {n : ℕ} (hl : 21105 ≤ n) (hu : n < 21121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21105 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 21057 ≤ n) (hu : n < 21121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21073
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 21089
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 21105
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [21121, 179, 2347, 5281, 1, 503, 571, 139, 7043, 2113, 113, 587, 3019, 10567, 1409, 1321]

private theorem subinterval10_0 {n : ℕ} (hl : 21121 ≤ n) (hu : n < 21137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21121 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [919, 271, 21139, 151, 29, 11, 21143, 881, 4229, 109, 53, 311, 21149, 47, 1627, 661]

private theorem subinterval10_16 {n : ℕ} (hl : 21137 ≤ n) (hu : n < 21153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21137 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [641, 1511, 4231, 43, 21157, 149, 2351, 1, 3023, 3527, 21163, 37, 83, 557, 347, 0]

private theorem subinterval10_32 {n : ℕ} (hl : 21153 ≤ n) (hu : n < 21169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21153 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [21169, 73, 7057, 79, 683, 3529, 7, 2647, 181, 10589, 21179, 353, 359, 89, 307, 331]

private theorem subinterval10_48 {n : ℕ} (hl : 21169 ≤ n) (hu : n < 21185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21169 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 21121 ≤ n) (hu : n < 21185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21137
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 21153
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 21169
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [223, 107, 21187, 5297, 1009, 163, 21191, 883, 21193, 10597, 157, 757, 47, 3533, 43, 53]

private theorem subinterval11_0 {n : ℕ} (hl : 21185 ≤ n) (hu : n < 21201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21185 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [191, 10601, 233, 19, 4241, 461, 7069, 241, 167, 101, 21211, 5303, 2357, 10607, 4243, 13]

private theorem subinterval11_16 {n : ℕ} (hl : 21201 ≤ n) (hu : n < 21217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21201 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [433, 2, 643, 1061, 21221, 131, 1117, 379, 283, 10613, 21227, 61, 71, 193, 337, 1327]

private theorem subinterval11_32 {n : ℕ} (hl : 21217 ≤ n) (hu : n < 21233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21217 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [1249, 3539, 137, 5309, 7079, 41, 317, 0, 1931, 43, 97, 113, 607, 3541, 21247, 83]

private theorem subinterval11_48 {n : ℕ} (hl : 21233 ≤ n) (hu : n < 21249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21233 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 21185 ≤ n) (hu : n < 21249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21201
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 21217
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 21233
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [787, 17, 269, 0, 401, 10627, 109, 2657, 733, 1181, 3037, 1063, 373, 10631, 1933, 443]

private theorem subinterval12_0 {n : ℕ} (hl : 21249 ≤ n) (hu : n < 21265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21249 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [4253, 31, 139, 409, 21269, 709, 239, 2659, 1013, 967, 37, 197, 21277, 10639, 173, 1]

private theorem subinterval12_16 {n : ℕ} (hl : 21265 ≤ n) (hu : n < 21281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21265 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [1637, 3547, 21283, 313, 43, 367, 3041, 887, 349, 2129, 151, 5323, 199, 2, 4259, 1]

private theorem subinterval12_32 {n : ℕ} (hl : 21281 ≤ n) (hu : n < 21297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21281 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [229, 463, 59, 71, 179, 10651, 263, 2663, 4261, 67, 149, 761, 7103, 2131, 211, 37]

private theorem subinterval12_48 {n : ℕ} (hl : 21297 ≤ n) (hu : n < 21313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21297 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 21249 ≤ n) (hu : n < 21313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21265
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 21281
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 21297
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [21313, 10657, 29, 1, 21317, 19, 21319, 41, 103, 1523, 21323, 1777, 853, 10663, 7109, 43]

private theorem subinterval13_0 {n : ℕ} (hl : 21313 ≤ n) (hu : n < 21329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21313 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [277, 79, 257, 5333, 547, 10667, 251, 127, 1123, 227, 2371, 97, 21341, 3557, 3049, 29]

private theorem subinterval13_16 {n : ℕ} (hl : 21329 ≤ n) (hu : n < 21345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21329 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [1423, 821, 21347, 593, 577, 61, 647, 157, 163, 3559, 4271, 281, 113, 181, 53, 89]

private theorem subinterval13_32 {n : ℕ} (hl : 21345 ≤ n) (hu : n < 21361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21345 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [521, 971, 7121, 109, 4273, 1187, 929, 2671, 419, 2137, 71, 137, 67, 10687, 19, 167]

private theorem subinterval13_48 {n : ℕ} (hl : 21361 ≤ n) (hu : n < 21377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21361 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 21313 ≤ n) (hu : n < 21377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21329
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 21345
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 21361
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [21377, 509, 21379, 1069, 7127, 10691, 21383, 0, 47, 37, 7129, 5347, 293, 31, 21391, 191]

private theorem subinterval14_0 {n : ℕ} (hl : 21377 ≤ n) (hu : n < 21393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21377 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [2377, 563, 389, 1783, 21397, 823, 1019, 107, 21401, 41, 1259, 5351, 1427, 139, 21407, 223]

private theorem subinterval14_16 {n : ℕ} (hl : 21393 ≤ n) (hu : n < 21409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21393 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [271, 2141, 61, 101, 23, 83, 4283, 2677, 59, 10709, 21419, 0, 691, 10711, 193, 13]

private theorem subinterval14_32 {n : ℕ} (hl : 21409 ≤ n) (hu : n < 21425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21409 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [857, 3571, 3061, 487, 2381, 2143, 739, 47, 21433, 1531, 1429, 233, 97, 397, 1949, 67]

private theorem subinterval14_48 {n : ℕ} (hl : 21425 ≤ n) (hu : n < 21441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21425 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 21377 ≤ n) (hu : n < 21441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21393
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 21409
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 21425
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [1021, 151, 523, 1787, 4289, 10723, 2383, 383, 241, 13, 1129, 173, 7151, 631, 613, 149]

private theorem subinterval15_0 {n : ℕ} (hl : 21441 ≤ n) (hu : n < 21457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21441 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [499, 10729, 311, 37, 1951, 2, 127, 2683, 53, 10733, 21467, 1789, 3067, 113, 421, 61]

private theorem subinterval15_16 {n : ℕ} (hl : 21457 ≤ n) (hu : n < 21473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21457 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [197, 1193, 859, 59, 7159, 10739, 457, 179, 21481, 467, 31, 131, 4297, 3581, 21487, 79]

private theorem subinterval15_32 {n : ℕ} (hl : 21473 ≤ n) (hu : n < 21489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21473 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [29, 307, 21491, 199, 21493, 977, 1433, 2687, 83, 3583, 21499, 43, 2389, 827, 21503, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 21489 ≤ n) (hu : n < 21505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21489 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 21441 ≤ n) (hu : n < 21505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21457
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 21473
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 21489
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_4 {n : ℕ} (hl : 20481 ≤ n) (hu : n < 21505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20545
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 20609
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 20673
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 20737
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 20801
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 20865
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 20929
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 20993
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 21057
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 21121
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 21185
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 21249
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 21313
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 21377
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 21441
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
