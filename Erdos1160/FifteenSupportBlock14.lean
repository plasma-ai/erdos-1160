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

private def witnesses0_0 : List ℕ := [991, 15361, 11, 7681, 1229, 569, 30727, 167, 10243, 439, 389, 197, 421, 127, 683, 113]

private theorem subinterval0_0 {n : ℕ} (hl : 30721 ≤ n) (hu : n < 30737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30721 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [4391, 109, 521, 53, 10247, 809, 433, 61, 43, 15373, 277, 7687, 317, 41, 191, 1]

private theorem subinterval0_16 {n : ℕ} (hl : 30737 ≤ n) (hu : n < 30753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30737 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [67, 15377, 6151, 233, 30757, 2, 10253, 769, 1619, 1709, 30763, 7691, 293, 15383, 2797, 641]

private theorem subinterval0_32 {n : ℕ} (hl : 30753 ≤ n) (hu : n < 30769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30753 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [1061, 181, 263, 157, 30773, 223, 1231, 3847, 10259, 1399, 4397, 0, 30781, 15391, 331, 37]

private theorem subinterval0_48 {n : ℕ} (hl : 30769 ≤ n) (hu : n < 30785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30769 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 30721 ≤ n) (hu : n < 30785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30737
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 30753
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 30769
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [131, 733, 1811, 179, 311, 3079, 751, 1283, 83, 173, 2053, 7699, 103, 59, 1621, 0]

private theorem subinterval1_0 {n : ℕ} (hl : 30785 ≤ n) (hu : n < 30801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30785 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [10267, 15401, 30803, 151, 101, 211, 163, 3851, 30809, 79, 2801, 7703, 10271, 71, 6163, 107]

private theorem subinterval1_16 {n : ℕ} (hl : 30801 ≤ n) (hu : n < 30817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30801 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [30817, 811, 10273, 67, 37, 467, 2371, 3853, 137, 15413, 1063, 367, 30829, 3083, 239, 47]

private theorem subinterval1_32 {n : ℕ} (hl : 30817 ≤ n) (hu : n < 30833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30817 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [2803, 571, 881, 593, 541, 907, 30839, 257, 30841, 2203, 149, 701, 199, 97, 283, 241]

private theorem subinterval1_48 {n : ℕ} (hl : 30833 ≤ n) (hu : n < 30849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30833 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 30785 ≤ n) (hu : n < 30849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30801
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 30817
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 30833
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [113, 617, 30851, 857, 30853, 15427, 17, 29, 523, 139, 30859, 1543, 127, 1187, 4409, 643]

private theorem subinterval2_0 {n : ℕ} (hl : 30849 ≤ n) (hu : n < 30865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30849 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [6173, 61, 10289, 7717, 30869, 2, 30871, 227, 251, 359, 19, 83, 401, 15439, 73, 193]

private theorem subinterval2_16 {n : ℕ} (hl : 30865 ≤ n) (hu : n < 30881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30865 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [30881, 5147, 347, 1103, 71, 15443, 461, 0, 79, 3089, 1471, 7723, 30893, 271, 167, 1931]

private theorem subinterval2_32 {n : ℕ} (hl : 30881 ≤ n) (hu : n < 30897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30881 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [3433, 2207, 11, 103, 2377, 15451, 10301, 3863, 883, 101, 997, 7727, 10303, 281, 30911, 0]

private theorem subinterval2_48 {n : ℕ} (hl : 30897 ≤ n) (hu : n < 30913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30897 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 30849 ≤ n) (hu : n < 30913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30865
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 30881
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 30897
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [1627, 41, 229, 131, 719, 5153, 631, 773, 937, 15461, 107, 859, 1237, 7, 61, 1933]

private theorem subinterval3_0 {n : ℕ} (hl : 30913 ≤ n) (hu : n < 30929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30913 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [197, 1031, 30931, 19, 491, 15467, 269, 1289, 30937, 499, 10313, 1, 30941, 191, 97, 967]

private theorem subinterval3_16 {n : ℕ} (hl : 30929 ≤ n) (hu : n < 30945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30929 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [2063, 15473, 4421, 2579, 30949, 619, 181, 73, 2381, 67, 151, 109, 607, 673, 373, 43]

private theorem subinterval3_32 {n : ℕ} (hl : 30945 ≤ n) (hu : n < 30961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30945 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [4423, 137, 10321, 7741, 563, 397, 179, 79, 37, 163, 30971, 89, 659, 911, 59, 1]

private theorem subinterval3_48 {n : ℕ} (hl : 30961 ≤ n) (hu : n < 30977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30961 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 30913 ≤ n) (hu : n < 30977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30929
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 30945
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 30961
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [30977, 1721, 2383, 1549, 449, 2213, 30983, 1291, 6197, 15493, 313, 127, 233, 1033, 1823, 149]

private theorem subinterval4_0 {n : ℕ} (hl : 30977 ≤ n) (hu : n < 30993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30977 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [10331, 15497, 6199, 0, 223, 1409, 10333, 0, 1069, 5167, 103, 337, 53, 419, 307, 19]

private theorem subinterval4_16 {n : ℕ} (hl : 30993 ≤ n) (hu : n < 31009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30993 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [2819, 443, 10337, 7753, 31013, 1723, 6203, 3877, 211, 1193, 31019, 0, 463, 15511, 383, 277]

private theorem subinterval4_32 {n : ℕ} (hl : 31009 ≤ n) (hu : n < 31025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31009 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [73, 5171, 71, 7757, 10343, 107, 31, 431, 31033, 263, 2069, 7759, 757, 739, 31039, 97]

private theorem subinterval4_48 {n : ℕ} (hl : 31025 ≤ n) (hu : n < 31041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31025 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 30977 ≤ n) (hu : n < 31041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30993
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 31009
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 31025
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [3449, 83, 839, 199, 887, 43, 131, 3881, 509, 23, 31051, 1109, 941, 15527, 6211, 647]

private theorem subinterval5_0 {n : ℕ} (hl : 31041 ≤ n) (hu : n < 31057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31041 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [2389, 293, 29, 1553, 349, 167, 31063, 353, 109, 317, 661, 863, 31069, 239, 10357, 971]

private theorem subinterval5_16 {n : ℕ} (hl : 31057 ≤ n) (hu : n < 31073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31057 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [193, 5179, 113, 457, 1151, 379, 31079, 37, 31081, 15541, 797, 409, 6217, 157, 4441, 67]

private theorem subinterval5_32 {n : ℕ} (hl : 31073 ≤ n) (hu : n < 31089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31073 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [241, 3109, 31091, 2591, 59, 2221, 691, 23, 257, 73, 227, 311, 1481, 15551, 1637, 1]

private theorem subinterval5_48 {n : ℕ} (hl : 31089 ≤ n) (hu : n < 31105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31089 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 31041 ≤ n) (hu : n < 31105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31057
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 31073
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 31089
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [6221, 151, 10369, 101, 2393, 61, 587, 3889, 3457, 331, 127, 2593, 37, 15559, 41, 389]

private theorem subinterval6_0 {n : ℕ} (hl : 31105 ≤ n) (hu : n < 31121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31105 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [31121, 2, 31123, 251, 83, 197, 1831, 1297, 4447, 283, 1153, 181, 191, 5189, 479, 139]

private theorem subinterval6_16 {n : ℕ} (hl : 31121 ≤ n) (hu : n < 31137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31121 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [107, 15569, 31139, 173, 149, 677, 1483, 229, 6229, 179, 31147, 599, 3461, 89, 31151, 59]

private theorem subinterval6_32 {n : ℕ} (hl : 31137 ≤ n) (hu : n < 31153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31137 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [31153, 421, 67, 7789, 4451, 577, 31159, 41, 47, 15581, 2833, 53, 271, 15583, 3463, 487]

private theorem subinterval6_48 {n : ℕ} (hl : 31153 ≤ n) (hu : n < 31169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31153 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 31105 ≤ n) (hu : n < 31169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31121
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 31137
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 31153
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [439, 1039, 73, 7793, 10391, 109, 43, 433, 31177, 131, 547, 1559, 31181, 5197, 31183, 1949]

private theorem subinterval7_0 {n : ℕ} (hl : 31169 ≤ n) (hu : n < 31185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31169 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [11, 503, 2399, 113, 31189, 3119, 281, 557, 31193, 1733, 367, 709, 10399, 821, 4457, 0]

private theorem subinterval7_16 {n : ℕ} (hl : 31185 ≤ n) (hu : n < 31201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31185 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [761, 15601, 3467, 269, 5, 743, 2837, 83, 103, 3121, 59, 0, 13, 15607, 2081, 1951]

private theorem subinterval7_32 {n : ℕ} (hl : 31201 ≤ n) (hu : n < 31217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31201 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [53, 43, 31219, 223, 3469, 233, 31223, 1301, 1249, 1201, 1487, 211, 167, 347, 31231, 61]

private theorem subinterval7_48 {n : ℕ} (hl : 31217 ≤ n) (hu : n < 31233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31217 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 31169 ≤ n) (hu : n < 31233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31185
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 31201
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 31217
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [359, 97, 6247, 137, 31237, 15619, 89, 71, 4463, 127, 199, 107, 2083, 919, 31247, 0]

private theorem subinterval8_0 {n : ℕ} (hl : 31233 ≤ n) (hu : n < 31249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31233 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [31249, 2, 947, 601, 31253, 5209, 47, 3907, 151, 15629, 31259, 521, 727, 29, 613, 977]

private theorem subinterval8_16 {n : ℕ} (hl : 31249 ≤ n) (hu : n < 31265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31249 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [37, 193, 31267, 7817, 1489, 59, 31271, 1303, 2843, 823, 139, 1117, 31277, 401, 1009, 23]

private theorem subinterval8_32 {n : ℕ} (hl : 31265 ≤ n) (hu : n < 31281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31265 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [10427, 15641, 109, 79, 6257, 15643, 10429, 3911, 467, 149, 83, 7823, 61, 15647, 569, 163]

private theorem subinterval8_48 {n : ℕ} (hl : 31281 ≤ n) (hu : n < 31297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31281 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 31233 ≤ n) (hu : n < 31297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31249
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 31265
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 31281
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [263, 15649, 10433, 313, 277, 47, 1361, 43, 2087, 1423, 31307, 2609, 239, 101, 71, 103]

private theorem subinterval9_0 {n : ℕ} (hl : 31297 ≤ n) (hu : n < 31313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31297 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [181, 307, 6263, 7829, 73, 2237, 31319, 0, 31321, 15661, 197, 191, 179, 227, 31327, 89]

private theorem subinterval9_16 {n : ℕ} (hl : 31313 ≤ n) (hu : n < 31329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31313 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [1, 241, 97, 373, 31333, 15667, 2089, 3917, 31337, 1741, 37, 1567, 337, 15671, 2411, 653]

private theorem subinterval9_32 {n : ℕ} (hl : 31329 ≤ n) (hu : n < 31345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31329 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [6269, 2239, 43, 461, 47, 19, 293, 3919, 1493, 257, 6271, 67, 31357, 15679, 10453, 0]

private theorem subinterval9_48 {n : ℕ} (hl : 31345 ≤ n) (hu : n < 31361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31345 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 31297 ≤ n) (hu : n < 31361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31313
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 31329
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 31345
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [2851, 5227, 397, 7841, 41, 15683, 4481, 1307, 127, 3137, 10457, 31, 229, 83, 251, 53]

private theorem subinterval10_0 {n : ℕ} (hl : 31361 ≤ n) (hu : n < 31377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31361 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [10459, 541, 31379, 523, 4483, 71, 317, 3923, 6277, 5231, 31387, 59, 10463, 73, 31391, 109]

private theorem subinterval10_16 {n : ℕ} (hl : 31377 ≤ n) (hu : n < 31393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31377 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [31393, 1427, 23, 167, 31397, 5233, 1847, 157, 1163, 2243, 1013, 2617, 571, 383, 29, 151]

private theorem subinterval10_32 {n : ℕ} (hl : 31393 ≤ n) (hu : n < 31409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31393 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [641, 349, 311, 7853, 283, 139, 103, 0, 353, 683, 3491, 1571, 2417, 5237, 7, 491]

private theorem subinterval10_48 {n : ℕ} (hl : 31409 ≤ n) (hu : n < 31425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31409 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 31361 ≤ n) (hu : n < 31425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31377
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 31393
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 31409
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [419, 827, 2857, 97, 593, 449, 10477, 3929, 17, 31, 6287, 271, 499, 1429, 211, 131]

private theorem subinterval11_0 {n : ℕ} (hl : 31425 ≤ n) (hu : n < 31441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31425 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [1367, 199, 223, 1123, 331, 1747, 59, 3931, 953, 37, 4493, 2621, 443, 15727, 233, 983]

private theorem subinterval11_16 {n : ℕ} (hl : 31441 ≤ n) (hu : n < 31457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31441 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [379, 107, 193, 1, 10487, 15731, 431, 23, 31, 15733, 617, 7867, 31469, 1049, 2861, 281]

private theorem subinterval11_32 {n : ℕ} (hl : 31457 ≤ n) (hu : n < 31473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31457 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [269, 15737, 1259, 61, 31477, 15739, 1499, 787, 31481, 53, 1657, 463, 2099, 173, 23, 41]

private theorem subinterval11_48 {n : ℕ} (hl : 31473 ≤ n) (hu : n < 31489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31473 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 31425 ≤ n) (hu : n < 31489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31441
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 31457
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 31473
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [31489, 67, 3499, 7873, 409, 181, 6299, 127, 10499, 15749, 2423, 0, 109, 829, 10501, 179]

private theorem subinterval12_0 {n : ℕ} (hl : 31489 ≤ n) (hu : n < 31505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31489 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [6301, 89, 643, 7877, 389, 137, 31511, 101, 31513, 2251, 191, 7879, 31517, 103, 733, 197]

private theorem subinterval12_16 {n : ℕ} (hl : 31505 ≤ n) (hu : n < 31521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31505 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [79, 15761, 1087, 71, 97, 1433, 113, 563, 769, 1051, 31531, 7883, 457, 15767, 53, 73]

private theorem subinterval12_32 {n : ℕ} (hl : 31521 ≤ n) (hu : n < 31537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31521 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [61, 1213, 10513, 83, 31541, 751, 31543, 3943, 701, 15773, 31547, 239, 4507, 631, 809, 29]

private theorem subinterval12_48 {n : ℕ} (hl : 31537 ≤ n) (hu : n < 31553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31537 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 31489 ≤ n) (hu : n < 31553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31505
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 31521
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 31537
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [227, 1753, 6311, 23, 157, 509, 151, 263, 853, 367, 167, 607, 107, 5261, 31567, 1973]

private theorem subinterval13_0 {n : ℕ} (hl : 31553 ≤ n) (hu : n < 31569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31553 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [619, 41, 241, 877, 31573, 15787, 421, 3947, 347, 277, 1373, 1579, 29, 15791, 31583, 0]

private theorem subinterval13_16 {n : ℕ} (hl : 31569 ≤ n) (hu : n < 31585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31569 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [6317, 929, 10529, 149, 1019, 2, 4513, 359, 10531, 15797, 89, 2633, 1663, 61, 3511, 79]

private theorem subinterval13_32 {n : ℕ} (hl : 31585 ≤ n) (hu : n < 31601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31585 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [31601, 229, 17, 7901, 43, 15803, 31607, 439, 433, 109, 257, 1129, 313, 479, 6323, 19]

private theorem subinterval13_48 {n : ℕ} (hl : 31601 ≤ n) (hu : n < 31617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31601 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 31553 ≤ n) (hu : n < 31617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31569
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 31585
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 31601
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [1171, 15809, 4517, 31, 307, 163, 127, 67, 23, 251, 31627, 7907, 811, 3163, 673, 659]

private theorem subinterval14_0 {n : ℕ} (hl : 31617 ≤ n) (hu : n < 31633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31617 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [4519, 15817, 37, 719, 1861, 5273, 1091, 113, 199, 1217, 31643, 293, 6329, 15823, 137, 43]

private theorem subinterval14_16 {n : ℕ} (hl : 31633 ≤ n) (hu : n < 31649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31633 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [31649, 211, 1021, 193, 3517, 19, 487, 1319, 31657, 1439, 173, 1583, 4523, 1759, 31663, 1979]

private theorem subinterval14_32 {n : ℕ} (hl : 31649 ≤ n) (hu : n < 31665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31649 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [2111, 223, 31667, 29, 2879, 3167, 23, 107, 1667, 5279, 181, 7919, 10559, 337, 401, 0]

private theorem subinterval14_48 {n : ℕ} (hl : 31665 ≤ n) (hu : n < 31681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31665 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 31617 ≤ n) (hu : n < 31681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31633
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 31649
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 31665
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [2437, 73, 179, 1, 6337, 5281, 31687, 233, 503, 3169, 67, 139, 773, 53, 2113, 283]

private theorem subinterval15_0 {n : ℕ} (hl : 31681 ≤ n) (hu : n < 31697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31681 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [1093, 587, 31699, 317, 10567, 131, 647, 1321, 373, 191, 271, 7927, 857, 151, 1669, 991]

private theorem subinterval15_16 {n : ℕ} (hl : 31697 ≤ n) (hu : n < 31713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31697 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [11, 157, 6343, 881, 197, 15859, 109, 61, 31721, 311, 31723, 103, 47, 547, 31727, 661]

private theorem subinterval15_32 {n : ℕ} (hl : 31713 ≤ n) (hu : n < 31729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31713 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [31729, 167, 1511, 7933, 2441, 43, 577, 3967, 149, 2267, 1867, 0, 31741, 269, 3527, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 31729 ≤ n) (hu : n < 31745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31729 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 31681 ≤ n) (hu : n < 31745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31697
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 31713
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 31729
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_14 {n : ℕ} (hl : 30721 ≤ n) (hu : n < 31745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30785
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 30849
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 30913
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 30977
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 31041
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 31105
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 31169
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 31233
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 31297
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 31361
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 31425
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 31489
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 31553
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 31617
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 31681
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
