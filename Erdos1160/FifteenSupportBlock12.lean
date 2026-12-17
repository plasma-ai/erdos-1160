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

private def witnesses0_0 : List ℕ := [541, 59, 37, 107, 79, 1103, 241, 239, 43, 14341, 3187, 101, 5737, 683, 28687, 163]

private theorem subinterval0_0 {n : ℕ} (hl : 28673 ≤ n) (hu : n < 28689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28673 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [131, 151, 2207, 797, 4099, 14347, 1913, 211, 28697, 4783, 2609, 41, 1063, 127, 28703, 0]

private theorem subinterval0_16 {n : ℕ} (hl : 28689 ≤ n) (hu : n < 28705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28689 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [5741, 463, 1367, 7177, 1511, 29, 28711, 97, 563, 293, 5743, 2393, 13, 173, 3191, 359]

private theorem subinterval0_32 {n : ℕ} (hl : 28705 ≤ n) (hu : n < 28721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28705 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [373, 4787, 28723, 167, 383, 271, 1249, 19, 28729, 17, 157, 653, 487, 4789, 821, 449]

private theorem subinterval0_48 {n : ℕ} (hl : 28721 ≤ n) (hu : n < 28737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28721 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 28673 ≤ n) (hu : n < 28737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28689
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 28705
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 28721
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [103, 14369, 991, 479, 701, 2053, 67, 3593, 5749, 1597, 89, 7187, 7, 23, 28751, 599]

private theorem subinterval1_0 {n : ℕ} (hl : 28737 ≤ n) (hu : n < 28753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28737 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [28753, 1307, 71, 79, 193, 4793, 28759, 719, 9587, 197, 587, 47, 523, 757, 223, 31]

private theorem subinterval1_16 {n : ℕ} (hl : 28753 ≤ n) (hu : n < 28769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28753 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [2213, 137, 28771, 7193, 139, 14387, 1151, 109, 4111, 14389, 181, 1439, 1693, 41, 269, 257]

private theorem subinterval1_32 {n : ℕ} (hl : 28769 ≤ n) (hu : n < 28785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28769 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [101, 389, 2617, 2399, 28789, 2879, 457, 61, 28793, 4799, 443, 313, 331, 17, 929, 0]

private theorem subinterval1_48 {n : ℕ} (hl : 28785 ≤ n) (hu : n < 28801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28785 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 28737 ≤ n) (hu : n < 28801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28753
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 28769
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 28785
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [347, 14401, 9601, 379, 823, 4801, 28807, 277, 97, 67, 613, 1, 28813, 14407, 113, 1801]

private theorem subinterval2_0 {n : ℕ} (hl : 28801 ≤ n) (hu : n < 28817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28801 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [28817, 1601, 179, 131, 739, 14411, 41, 1201, 1153, 71, 3203, 7207, 227, 2, 2621, 53]

private theorem subinterval2_16 {n : ℕ} (hl : 28817 ≤ n) (hu : n < 28833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28817 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [1373, 1109, 79, 89, 28837, 14419, 9613, 103, 191, 23, 28843, 7211, 641, 14423, 317, 601]

private theorem subinterval2_32 {n : ℕ} (hl : 28833 ≤ n) (hu : n < 28849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28833 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [1697, 577, 163, 7213, 61, 229, 199, 3607, 9619, 307, 28859, 0, 31, 14431, 1069, 41]

private theorem subinterval2_48 {n : ℕ} (hl : 28849 ≤ n) (hu : n < 28865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28849 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 28801 ≤ n) (hu : n < 28865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28817
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 28833
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 28849
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [251, 283, 28867, 1031, 9623, 2887, 28871, 401, 2221, 14437, 11, 7219, 431, 4813, 28879, 1]

private theorem subinterval3_0 {n : ℕ} (hl : 28865 ≤ n) (hu : n < 28881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28865 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [3209, 2063, 1699, 83, 109, 101, 9629, 157, 4127, 107, 173, 233, 9631, 14447, 5779, 43]

private theorem subinterval3_16 {n : ℕ} (hl : 28881 ≤ n) (hu : n < 28897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28881 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [71, 14449, 1, 1, 28901, 4817, 4129, 3613, 47, 149, 211, 73, 28909, 59, 419, 139]

private theorem subinterval3_32 {n : ℕ} (hl : 28897 ≤ n) (hu : n < 28913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28897 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [997, 79, 5783, 7229, 17, 761, 239, 241, 28921, 14461, 311, 1033, 89, 1607, 28927, 113]

private theorem subinterval3_48 {n : ℕ} (hl : 28913 ≤ n) (hu : n < 28929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28913 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 28865 ≤ n) (hu : n < 28929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28881
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 28897
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 28913
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [9643, 263, 4133, 2411, 28933, 37, 643, 3617, 1523, 53, 673, 1447, 877, 499, 281, 67]

private theorem subinterval4_0 {n : ℕ} (hl : 28929 ≤ n) (hu : n < 28945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28929 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [827, 353, 9649, 7237, 28949, 193, 131, 47, 3217, 467, 5791, 127, 1259, 14479, 197, 181]

private theorem subinterval4_16 {n : ℕ} (hl : 28945 ≤ n) (hu : n < 28961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28945 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [28961, 1609, 2633, 557, 1931, 2069, 349, 71, 491, 2897, 37, 7243, 4139, 439, 61, 1811]

private theorem subinterval4_32 {n : ℕ} (hl : 28961 ≤ n) (hu : n < 28977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28961 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [743, 14489, 28979, 0, 397, 337, 9661, 3623, 17, 4831, 101, 7247, 3221, 223, 547, 151]

private theorem subinterval4_48 {n : ℕ} (hl : 28977 ≤ n) (hu : n < 28993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28977 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 28929 ≤ n) (hu : n < 28993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28945
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 28961
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 28977
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [367, 109, 1933, 659, 271, 179, 617, 29, 1381, 853, 97, 2417, 5801, 14503, 293, 37]

private theorem subinterval5_0 {n : ℕ} (hl : 28993 ≤ n) (hu : n < 29009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28993 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [29009, 967, 433, 7253, 509, 163, 829, 0, 29017, 1319, 569, 1451, 29021, 691, 29023, 907]

private theorem subinterval5_16 {n : ℕ} (hl : 29009 ≤ n) (hu : n < 29025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29009 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [43, 631, 29027, 59, 29, 2903, 9677, 191, 29033, 1613, 5807, 61, 9679, 14519, 409, 0]

private theorem subinterval5_32 {n : ℕ} (hl : 29025 ≤ n) (hu : n < 29041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29025 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [257, 1117, 461, 137, 157, 103, 937, 3631, 421, 83, 139, 269, 1709, 199, 149, 227]

private theorem subinterval5_48 {n : ℕ} (hl : 29041 ≤ n) (hu : n < 29057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29041 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 28993 ≤ n) (hu : n < 29057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29009
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 29025
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 29041
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [593, 167, 29059, 1453, 3229, 1321, 29063, 173, 5813, 14533, 9689, 43, 709, 2, 4153, 79]

private theorem subinterval6_0 {n : ℕ} (hl : 29057 ≤ n) (hu : n < 29073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29057 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [881, 14537, 1163, 2423, 29077, 67, 359, 727, 2237, 131, 229, 661, 277, 14543, 59, 101]

private theorem subinterval6_16 {n : ℕ} (hl : 29073 ≤ n) (hu : n < 29089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29073 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [1531, 2909, 9697, 1039, 619, 373, 5, 3637, 61, 14549, 4157, 97, 29101, 14551, 109, 107]

private theorem subinterval6_32 {n : ℕ} (hl : 29089 ≤ n) (hu : n < 29105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29089 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [5821, 2, 2239, 383, 313, 71, 677, 1213, 4159, 14557, 647, 251, 2647, 211, 787, 0]

private theorem subinterval6_48 {n : ℕ} (hl : 29105 ≤ n) (hu : n < 29121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29105 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 29057 ≤ n) (hu : n < 29121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29073
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 29089
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 29105
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [571, 14561, 29123, 809, 233, 14563, 73, 331, 29129, 971, 29131, 7283, 83, 2081, 5827, 607]

private theorem subinterval7_0 {n : ℕ} (hl : 29121 ≤ n) (hu : n < 29137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29121 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [29137, 857, 883, 47, 181, 1619, 193, 3643, 67, 59, 29147, 347, 283, 53, 79, 911]

private theorem subinterval7_16 {n : ℕ} (hl : 29137 ≤ n) (hu : n < 29153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29137 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [29153, 113, 17, 197, 9719, 239, 2243, 0, 241, 2083, 9721, 317, 307, 4861, 29167, 1823]

private theorem subinterval7_32 {n : ℕ} (hl : 29153 ≤ n) (hu : n < 29169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29153 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [463, 2917, 941, 17, 29173, 503, 389, 521, 179, 1621, 29179, 1459, 137, 14591, 379, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 29169 ≤ n) (hu : n < 29185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29169 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 29121 ≤ n) (hu : n < 29185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29137
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 29153
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 29169
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [449, 14593, 47, 7297, 101, 139, 29191, 89, 263, 1327, 5839, 811, 97, 1123, 9733, 73]

private theorem subinterval8_0 {n : ℕ} (hl : 29185 ≤ n) (hu : n < 29201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29185 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [29201, 157, 53, 149, 59, 859, 29207, 1217, 29209, 127, 107, 109, 223, 541, 5843, 83]

private theorem subinterval8_16 {n : ℕ} (hl : 29201 ≤ n) (hu : n < 29217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29201 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [9739, 2087, 479, 487, 29221, 769, 191, 281, 167, 4871, 2657, 7307, 9743, 79, 29231, 29]

private theorem subinterval8_32 {n : ℕ} (hl : 29217 ≤ n) (hu : n < 29233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29217 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [41, 311, 1949, 7309, 173, 443, 4177, 43, 1, 14621, 29243, 2437, 5849, 2089, 9749, 457]

private theorem subinterval8_48 {n : ℕ} (hl : 29233 ≤ n) (hu : n < 29249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29233 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 29185 ≤ n) (hu : n < 29249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29201
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 29217
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 29233
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [2659, 13, 29251, 103, 199, 14627, 5851, 53, 1721, 14629, 3251, 1, 1009, 4877, 2251, 59]

private theorem subinterval9_0 {n : ℕ} (hl : 29249 ≤ n) (hu : n < 29265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29249 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [1951, 14633, 113, 271, 29269, 2927, 887, 3659, 401, 41, 1171, 563, 3253, 14639, 67, 61]

private theorem subinterval9_16 {n : ℕ} (hl : 29265 ≤ n) (hu : n < 29281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29265 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [89, 2, 227, 7321, 5857, 1627, 29287, 523, 751, 101, 1723, 2441, 2663, 151, 5, 1831]

private theorem subinterval9_32 {n : ℕ} (hl : 29281 ≤ n) (hu : n < 29297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29281 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [29297, 257, 353, 293, 9767, 23, 29303, 37, 5861, 14653, 9769, 431, 79, 977, 29311, 229]

private theorem subinterval9_48 {n : ℕ} (hl : 29297 ≤ n) (hu : n < 29313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29297 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 29249 ≤ n) (hu : n < 29313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29265
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 29281
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 29297
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [3257, 14657, 41, 349, 1543, 137, 337, 733, 269, 181, 71, 7331, 23, 43, 29327, 47]

private theorem subinterval10_0 {n : ℕ} (hl : 29313 ≤ n) (hu : n < 29329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29313 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [211, 419, 3259, 7333, 29333, 4889, 5867, 193, 127, 14669, 29339, 163, 61, 863, 9781, 131]

private theorem subinterval10_16 {n : ℕ} (hl : 29329 ≤ n) (hu : n < 29345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29329 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [5869, 73, 29347, 29, 1087, 587, 599, 1223, 197, 1129, 103, 179, 947, 233, 157, 367]

private theorem subinterval10_32 {n : ℕ} (hl : 29345 ≤ n) (hu : n < 29361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29345 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [9787, 277, 29363, 2447, 839, 14683, 251, 3671, 683, 89, 1277, 1049, 9791, 773, 47, 0]

private theorem subinterval10_48 {n : ℕ} (hl : 29361 ≤ n) (hu : n < 29377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29361 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 29313 ≤ n) (hu : n < 29377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29329
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 29345
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 29361
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [1013, 397, 1399, 113, 2671, 83, 29383, 3673, 653, 2099, 29387, 79, 29389, 2939, 101, 167]

private theorem subinterval11_0 {n : ℕ} (hl : 29377 ≤ n) (hu : n < 29393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29377 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [19, 71, 5879, 7349, 239, 14699, 29399, 0, 29401, 241, 1, 7351, 5881, 29, 4201, 919]

private theorem subinterval11_16 {n : ℕ} (hl : 29393 ≤ n) (hu : n < 29409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29393 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [9803, 173, 29411, 43, 439, 191, 53, 3677, 1279, 4903, 73, 1471, 467, 313, 29423, 613]

private theorem subinterval11_32 {n : ℕ} (hl : 29409 ≤ n) (hu : n < 29425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29409 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [107, 14713, 577, 1051, 29429, 109, 1549, 283, 9811, 14717, 7, 223, 29437, 359, 3271, 23]

private theorem subinterval11_48 {n : ℕ} (hl : 29425 ≤ n) (hu : n < 29441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29425 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 29377 ≤ n) (hu : n < 29441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29393
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 29409
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 29425
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [499, 701, 29443, 433, 151, 14723, 2677, 409, 601, 31, 9817, 199, 29453, 4909, 137, 263]

private theorem subinterval12_0 {n : ℕ} (hl : 29441 ≤ n) (hu : n < 29457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29441 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [1091, 103, 331, 491, 1733, 14731, 61, 127, 83, 1637, 373, 139, 47, 421, 2267, 307]

private theorem subinterval12_16 {n : ℕ} (hl : 29457 ≤ n) (hu : n < 29473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29457 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [29473, 14737, 131, 7369, 4211, 2, 719, 67, 317, 14741, 29483, 0, 5897, 641, 9829, 97]

private theorem subinterval12_32 {n : ℕ} (hl : 29473 ≤ n) (hu : n < 29489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29473 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [797, 983, 383, 101, 113, 14747, 347, 1229, 2269, 43, 9833, 59, 29501, 149, 181, 461]

private theorem subinterval12_48 {n : ℕ} (hl : 29489 ≤ n) (hu : n < 29505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29489 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 29441 ≤ n) (hu : n < 29505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29457
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 29473
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 29489
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [281, 14753, 1553, 2459, 1283, 227, 1093, 31, 2683, 4919, 5903, 157, 9839, 14759, 4217, 41]

private theorem subinterval13_0 {n : ℕ} (hl : 29505 ≤ n) (hu : n < 29521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29505 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [557, 509, 757, 61, 1181, 19, 29527, 3691, 193, 2953, 29531, 107, 4219, 14767, 179, 71]

private theorem subinterval13_16 {n : ℕ} (hl : 29521 ≤ n) (hu : n < 29537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29521 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [29537, 547, 271, 211, 229, 14771, 953, 1231, 311, 79, 67, 89, 2273, 197, 1019, 1847]

private theorem subinterval13_32 {n : ℕ} (hl : 29537 ≤ n) (hu : n < 29553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29537 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [9851, 2111, 257, 821, 2687, 14779, 167, 739, 103, 379, 47, 389, 73, 14783, 29567, 0]

private theorem subinterval13_48 {n : ℕ} (hl : 29553 ≤ n) (hu : n < 29569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29553 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 29505 ≤ n) (hu : n < 29569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29521
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 29537
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 29553
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [29569, 2957, 9857, 7393, 29573, 53, 7, 3697, 9859, 643, 2689, 0, 29581, 2113, 173, 1]

private theorem subinterval14_0 {n : ℕ} (hl : 29569 ≤ n) (hu : n < 29585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29569 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [97, 4931, 29587, 569, 1409, 269, 233, 137, 293, 14797, 1973, 151, 1741, 4933, 29599, 37]

private theorem subinterval14_16 {n : ℕ} (hl : 29585 ≤ n) (hu : n < 29601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29585 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [23, 41, 4229, 2467, 191, 131, 139, 3701, 1021, 47, 29611, 673, 9871, 67, 5923, 617]

private theorem subinterval14_32 {n : ℕ} (hl : 29601 ≤ n) (hu : n < 29617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29601 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [4231, 251, 1097, 1481, 1559, 4937, 2693, 1, 79, 14813, 53, 823, 29629, 2963, 83, 463]

private theorem subinterval14_48 {n : ℕ} (hl : 29617 ≤ n) (hu : n < 29633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29617 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 29569 ≤ n) (hu : n < 29633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29585
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 29601
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 29617
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [29633, 449, 5927, 239, 89, 73, 277, 0, 29641, 14821, 241, 7411, 5, 61, 1289, 109]

private theorem subinterval15_0 {n : ℕ} (hl : 29633 ≤ n) (hu : n < 29649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29633 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [9883, 593, 199, 353, 2281, 14827, 659, 337, 631, 4943, 223, 1483, 9887, 14831, 29663, 103]

private theorem subinterval15_16 {n : ℕ} (hl : 29649 ≤ n) (hu : n < 29665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29649 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [349, 163, 31, 7417, 29669, 5, 29671, 3709, 157, 401, 1187, 2473, 503, 71, 761, 53]

private theorem subinterval15_32 {n : ℕ} (hl : 29665 ≤ n) (hu : n < 29681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29665 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [443, 97, 29683, 181, 1979, 14843, 4241, 1237, 2699, 2969, 3299, 571, 1291, 101, 5939, 29]

private theorem subinterval15_48 {n : ℕ} (hl : 29681 ≤ n) (hu : n < 29697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29681 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 29633 ≤ n) (hu : n < 29697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29649
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 29665
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 29681
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_12 {n : ℕ} (hl : 28673 ≤ n) (hu : n < 29697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28737
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 28801
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 28865
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 28929
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 28993
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 29057
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 29121
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 29185
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 29249
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 29313
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 29377
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 29441
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 29505
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 29569
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 29633
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
