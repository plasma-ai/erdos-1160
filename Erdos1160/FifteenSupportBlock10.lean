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

private def witnesses0_0 : List ℕ := [71, 13313, 26627, 317, 859, 2663, 269, 3329, 26633, 193, 761, 6659, 683, 701, 1567, 37]

private theorem subinterval0_0 {n : ℕ} (hl : 26625 ≤ n) (hu : n < 26641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26625 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [26641, 173, 107, 6661, 5, 4441, 26647, 3331, 47, 41, 919, 2221, 2423, 13327, 1777, 1]

private theorem subinterval0_16 {n : ℕ} (hl : 26641 ≤ n) (hu : n < 26657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26641 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [61, 1481, 503, 43, 8887, 13331, 293, 101, 5333, 199, 2963, 113, 26669, 127, 179, 1667]

private theorem subinterval0_32 {n : ℕ} (hl : 26657 ≤ n) (hu : n < 26673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26657 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [523, 13337, 97, 0, 103, 13339, 8893, 29, 26681, 4447, 26683, 953, 593, 1213, 26687, 139]

private theorem subinterval0_48 {n : ℕ} (hl : 26673 ≤ n) (hu : n < 26689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26673 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 26625 ≤ n) (hu : n < 26689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26641
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 26657
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 26673
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [2053, 157, 41, 6673, 26693, 1483, 281, 71, 809, 1907, 26699, 89, 26701, 79, 43, 1669]

private theorem subinterval1_0 {n : ℕ} (hl : 26689 ≤ n) (hu : n < 26705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26689 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [109, 4451, 1571, 607, 307, 2671, 26711, 53, 26713, 37, 137, 6679, 26717, 73, 347, 167]

private theorem subinterval1_16 {n : ℕ} (hl : 26705 ≤ n) (hu : n < 26721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26705 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [2969, 431, 26723, 131, 1069, 83, 151, 257, 26729, 2, 26731, 163, 67, 13367, 5347, 557]

private theorem subinterval1_32 {n : ℕ} (hl : 26721 ≤ n) (hu : n < 26737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26721 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [26737, 461, 2971, 191, 17, 4457, 569, 3343, 1783, 311, 3821, 743, 1163, 107, 241, 11]

private theorem subinterval1_48 {n : ℕ} (hl : 26737 ≤ n) (hu : n < 26753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26737 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 26689 ≤ n) (hu : n < 26753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26705
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 26721
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 26737
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [863, 2, 5351, 6689, 991, 787, 26759, 223, 3823, 13381, 811, 6691, 101, 1487, 71, 239]

private theorem subinterval2_0 {n : ℕ} (hl : 26753 ≤ n) (hu : n < 26769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26753 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [8923, 2677, 1409, 97, 653, 1217, 17, 3347, 26777, 4463, 439, 103, 113, 1913, 26783, 0]

private theorem subinterval2_16 {n : ℕ} (hl : 26769 ≤ n) (hu : n < 26785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26769 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [487, 227, 8929, 181, 89, 19, 367, 197, 229, 13397, 233, 29, 211, 13399, 8933, 67]

private theorem subinterval2_32 {n : ℕ} (hl : 26785 ≤ n) (hu : n < 26801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26785 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [26801, 1489, 547, 6701, 1787, 1031, 2437, 1117, 83, 383, 331, 6703, 26813, 109, 173, 419]

private theorem subinterval2_48 {n : ℕ} (hl : 26801 ≤ n) (hu : n < 26817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26801 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 26753 ≤ n) (hu : n < 26817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26769
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 26785
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 26801
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [1277, 53, 2063, 149, 26821, 13411, 8941, 479, 37, 263, 193, 353, 271, 2683, 3833, 43]

private theorem subinterval3_0 {n : ℕ} (hl : 26817 ≤ n) (hu : n < 26833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26817 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [26833, 13417, 1789, 6709, 571, 71, 26839, 61, 389, 13421, 1579, 2237, 59, 433, 157, 839]

private theorem subinterval3_16 {n : ℕ} (hl : 26833 ≤ n) (hu : n < 26849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26833 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [26849, 179, 2441, 137, 8951, 463, 131, 373, 251, 1033, 1279, 79, 26861, 37, 26863, 73]

private theorem subinterval3_32 {n : ℕ} (hl : 26849 ≤ n) (hu : n < 26865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26849 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [199, 101, 401, 2239, 277, 2687, 53, 3359, 349, 1493, 43, 6719, 31, 151, 26879, 0]

private theorem subinterval3_48 {n : ℕ} (hl : 26865 ≤ n) (hu : n < 26881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26865 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 26817 ≤ n) (hu : n < 26881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26833
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 26849
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 26865
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [26881, 13441, 103, 47, 283, 4481, 167, 3361, 8963, 2689, 26891, 83, 26893, 113, 163, 1]

private theorem subinterval4_0 {n : ℕ} (hl : 26881 ≤ n) (hu : n < 26897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26881 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [2069, 4483, 727, 269, 61, 13451, 26903, 59, 5381, 1223, 8969, 7, 379, 23, 1583, 1]

private theorem subinterval4_16 {n : ℕ} (hl : 26897 ≤ n) (hu : n < 26913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26897 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [8971, 13457, 769, 2243, 2447, 313, 997, 673, 26921, 641, 109, 127, 359, 13463, 26927, 0]

private theorem subinterval4_32 {n : ℕ} (hl : 26913 ≤ n) (hu : n < 26929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26913 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [3847, 2693, 191, 6733, 1171, 2, 5387, 37, 73, 13469, 79, 449, 929, 709, 1283, 421]

private theorem subinterval4_48 {n : ℕ} (hl : 26929 ≤ n) (hu : n < 26945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26929 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 26881 ≤ n) (hu : n < 26945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26897
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 26913
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 26929
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [317, 499, 26947, 6737, 691, 11, 26951, 1123, 26953, 13477, 599, 293, 3851, 4493, 26959, 337]

private theorem subinterval5_0 {n : ℕ} (hl : 26945 ≤ n) (hu : n < 26961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26945 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [43, 61, 457, 107, 5393, 139, 101, 3371, 181, 2, 3853, 613, 37, 13487, 83, 281]

private theorem subinterval5_16 {n : ℕ} (hl : 26961 ≤ n) (hu : n < 26977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26961 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [509, 47, 17, 71, 26981, 1499, 223, 3373, 257, 131, 26987, 173, 197, 2699, 2999, 241]

private theorem subinterval5_32 {n : ℕ} (hl : 26977 ≤ n) (hu : n < 26993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26977 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [26993, 409, 5399, 397, 8999, 13499, 29, 0, 67, 587, 9001, 157, 491, 643, 239, 211]

private theorem subinterval5_48 {n : ℕ} (hl : 26993 ≤ n) (hu : n < 27009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26993 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 26945 ≤ n) (hu : n < 27009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26961
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 26977
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 26993
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [3001, 73, 27011, 2251, 227, 1039, 1801, 307, 27017, 79, 659, 193, 9007, 229, 443, 563]

private theorem subinterval6_0 {n : ℕ} (hl : 27009 ≤ n) (hu : n < 27025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27009 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [47, 13513, 13, 233, 179, 53, 27031, 109, 9011, 1931, 5407, 751, 1423, 1229, 9013, 0]

private theorem subinterval6_16 {n : ℕ} (hl : 27025 ≤ n) (hu : n < 27041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27025 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [3863, 4507, 27043, 6761, 601, 13523, 43, 23, 2459, 541, 127, 6763, 2081, 167, 773, 89]

private theorem subinterval6_32 {n : ℕ} (hl : 27041 ≤ n) (hu : n < 27057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27041 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [311, 163, 27059, 0, 27061, 1933, 97, 199, 5413, 347, 27067, 101, 1289, 2707, 107, 0]

private theorem subinterval6_48 {n : ℕ} (hl : 27057 ≤ n) (hu : n < 27073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27057 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 27009 ≤ n) (hu : n < 27073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27025
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 27041
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 27057
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [27073, 13537, 3, 967, 27077, 4513, 2083, 677, 59, 1231, 73, 61, 5417, 467, 9029, 1693]

private theorem subinterval7_0 {n : ℕ} (hl : 27073 ≤ n) (hu : n < 27089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27073 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [263, 43, 27091, 521, 821, 31, 5419, 1129, 79, 797, 3011, 271, 661, 4517, 27103, 0]

private theorem subinterval7_16 {n : ℕ} (hl : 27089 ≤ n) (hu : n < 27105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27089 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [139, 13553, 27107, 251, 27109, 2711, 1291, 3389, 1427, 4519, 29, 6779, 131, 149, 577, 113]

private theorem subinterval7_32 {n : ℕ} (hl : 27105 ≤ n) (hu : n < 27121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27105 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [733, 191, 9041, 6781, 31, 137, 27127, 3391, 9043, 2713, 2087, 17, 631, 13567, 5, 53]

private theorem subinterval7_48 {n : ℕ} (hl : 27121 ≤ n) (hu : n < 27137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27121 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 27073 ≤ n) (hu : n < 27137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27089
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 27105
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 27121
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [2467, 4523, 3877, 59, 109, 331, 27143, 0, 89, 277, 9049, 617, 1597, 181, 1429, 1697]

private theorem subinterval8_0 {n : ℕ} (hl : 27137 ≤ n) (hu : n < 27153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27137 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [431, 13577, 5431, 73, 2089, 367, 823, 97, 173, 503, 1181, 6791, 1811, 47, 3881, 283]

private theorem subinterval8_16 {n : ℕ} (hl : 27153 ≤ n) (hu : n < 27169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27153 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [269, 19, 3019, 6793, 937, 647, 1087, 79, 9059, 127, 27179, 151, 353, 13591, 41, 1699]

private theorem subinterval8_32 {n : ℕ} (hl : 27169 ≤ n) (hu : n < 27185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27169 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [5437, 197, 877, 971, 53, 2719, 27191, 103, 383, 13597, 37, 523, 27197, 1511, 461, 0]

private theorem subinterval8_48 {n : ℕ} (hl : 27185 ≤ n) (hu : n < 27201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27185 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 27137 ≤ n) (hu : n < 27201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27153
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 27169
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 27185
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [9067, 67, 2473, 2267, 5441, 223, 3023, 179, 23, 907, 27211, 6803, 193, 1237, 5443, 0]

private theorem subinterval9_0 {n : ℕ} (hl : 27201 ≤ n) (hu : n < 27217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27201 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [1601, 439, 211, 1361, 167, 349, 3889, 83, 1, 13613, 1433, 2269, 373, 389, 313, 37]

private theorem subinterval9_16 {n : ℕ} (hl : 27217 ≤ n) (hu : n < 27233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27217 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [241, 89, 419, 619, 1297, 13619, 27239, 227, 27241, 257, 1009, 139, 5449, 239, 2477, 131]

private theorem subinterval9_32 {n : ℕ} (hl : 27233 ≤ n) (hu : n < 27249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27233 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [293, 109, 229, 757, 27253, 13627, 79, 3407, 281, 59, 27259, 47, 233, 317, 199, 71]

private theorem subinterval9_48 {n : ℕ} (hl : 27249 ≤ n) (hu : n < 27265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27249 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 27201 ≤ n) (hu : n < 27265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27217
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 27233
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 27249
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [41, 13633, 149, 401, 67, 101, 27271, 487, 9091, 1049, 1091, 2273, 27277, 593, 433, 31]

private theorem subinterval10_0 {n : ℕ} (hl : 27265 ≤ n) (hu : n < 27281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27265 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [27281, 4547, 27283, 359, 107, 1949, 2099, 379, 941, 2729, 827, 6823, 557, 4549, 103, 853]

private theorem subinterval10_16 {n : ℕ} (hl : 27281 ≤ n) (hu : n < 27297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27281 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [337, 13649, 27299, 0, 1187, 73, 479, 3413, 127, 41, 83, 6827, 9103, 2731, 881, 569]

private theorem subinterval10_32 {n : ℕ} (hl : 27297 ≤ n) (hu : n < 27313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27297 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [191, 1951, 607, 6829, 463, 157, 1607, 683, 1301, 719, 307, 23, 1093, 1051, 9109, 61]

private theorem subinterval10_48 {n : ℕ} (hl : 27313 ≤ n) (hu : n < 27329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27313 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 27265 ≤ n) (hu : n < 27329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27281
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 27297
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 27313
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [27329, 911, 181, 6833, 3037, 173, 71, 17, 27337, 13669, 701, 1367, 1439, 2, 739, 1709]

private theorem subinterval11_0 {n : ℕ} (hl : 27329 ≤ n) (hu : n < 27345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27329 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [1823, 113, 41, 53, 3907, 547, 1013, 263, 1609, 97, 5471, 977, 829, 13679, 251, 0]

private theorem subinterval11_16 {n : ℕ} (hl : 27345 ≤ n) (hu : n < 27361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27345 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [27361, 13681, 1303, 6841, 421, 4561, 27367, 311, 3041, 23, 271, 2281, 883, 13687, 73, 59]

private theorem subinterval11_32 {n : ℕ} (hl : 27361 ≤ n) (hu : n < 27377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27361 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [3911, 2, 131, 5, 9127, 13691, 197, 163, 5477, 13693, 179, 167, 449, 83, 43, 107]

private theorem subinterval11_48 {n : ℕ} (hl : 27377 ≤ n) (hu : n < 27393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27377 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 27329 ≤ n) (hu : n < 27393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27345
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 27361
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 27377
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [397, 13697, 5479, 761, 27397, 103, 9133, 137, 53, 4567, 409, 31, 29, 193, 27407, 571]

private theorem subinterval12_0 {n : ℕ} (hl : 27393 ≤ n) (hu : n < 27409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27393 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [27409, 2741, 9137, 89, 347, 1523, 5483, 149, 37, 13709, 3917, 457, 1613, 13711, 277, 857]

private theorem subinterval12_16 {n : ℕ} (hl : 27409 ≤ n) (hu : n < 27425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27409 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [1097, 653, 27427, 6857, 223, 211, 27431, 127, 3919, 43, 59, 1, 27437, 269, 1193, 1]

private theorem subinterval12_32 {n : ℕ} (hl : 27425 ≤ n) (hu : n < 27441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27425 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [3049, 13721, 2111, 2287, 499, 13723, 1307, 73, 27449, 61, 283, 6863, 9151, 53, 19, 0]

private theorem subinterval12_48 {n : ℕ} (hl : 27441 ≤ n) (hu : n < 27457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27441 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 27393 ≤ n) (hu : n < 27457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27409
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 27425
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 27441
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [27457, 13729, 113, 1373, 3923, 199, 947, 3433, 1831, 443, 227, 109, 2113, 67, 9157, 101]

private theorem subinterval13_0 {n : ℕ} (hl : 27457 ≤ n) (hu : n < 27473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27457 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [331, 241, 157, 6869, 71, 1249, 27479, 229, 27481, 151, 9161, 6871, 239, 509, 27487, 859]

private theorem subinterval13_16 {n : ℕ} (hl : 27473 ≤ n) (hu : n < 27489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27473 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [17, 2749, 743, 79, 1447, 233, 47, 491, 887, 4583, 257, 1, 103, 13751, 3929, 191]

private theorem subinterval13_32 {n : ℕ} (hl : 27489 ≤ n) (hu : n < 27505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27489 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [5501, 809, 173, 13, 27509, 131, 61, 181, 1019, 13757, 5503, 2293, 3931, 13759, 9173, 43]

private theorem subinterval13_48 {n : ℕ} (hl : 27505 ≤ n) (hu : n < 27521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27505 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 27457 ≤ n) (hu : n < 27521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27473
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 27489
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 27505
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [73, 139, 1619, 983, 367, 13763, 27527, 31, 27529, 2753, 23, 6883, 2503, 353, 5507, 1721]

private theorem subinterval14_0 {n : ℕ} (hl : 27521 ≤ n) (hu : n < 27537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27521 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [137, 281, 27539, 0, 27541, 293, 9181, 313, 787, 4591, 163, 97, 3061, 29, 27551, 0]

private theorem subinterval14_16 {n : ℕ} (hl : 27537 ≤ n) (hu : n < 27553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27537 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [467, 599, 167, 1, 1621, 1531, 127, 53, 9187, 13781, 641, 2297, 149, 179, 1021, 1723]

private theorem subinterval14_32 {n : ℕ} (hl : 27553 ≤ n) (hu : n < 27569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27553 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [1451, 919, 349, 113, 101, 811, 1103, 383, 109, 13789, 317, 197, 27581, 4597, 27583, 431]

private theorem subinterval14_48 {n : ℕ} (hl : 27569 ≤ n) (hu : n < 27585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27569 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 27521 ≤ n) (hu : n < 27585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27537
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 27553
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 27569
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [613, 1061, 563, 19, 587, 89, 541, 3449, 673, 73, 5519, 6899, 9199, 13799, 193, 0]

private theorem subinterval15_0 {n : ℕ} (hl : 27585 ≤ n) (hu : n < 27601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27585 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [3943, 373, 3067, 103, 5521, 107, 1453, 29, 9203, 251, 27611, 59, 521, 13807, 263, 863]

private theorem subinterval15_16 {n : ℕ} (hl : 27601 ≤ n) (hu : n < 27617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27601 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [27617, 4603, 389, 1381, 31, 1973, 1201, 1151, 17, 727, 9209, 6907, 3947, 307, 27631, 157]

private theorem subinterval15_32 {n : ℕ} (hl : 27617 ≤ n) (hu : n < 27633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27617 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [151, 337, 5527, 47, 953, 1063, 83, 691, 211, 271, 359, 6911, 97, 601, 27647, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 27633 ≤ n) (hu : n < 27649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27633 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 27585 ≤ n) (hu : n < 27649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27601
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 27617
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 27633
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_10 {n : ℕ} (hl : 26625 ≤ n) (hu : n < 27649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26689
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 26753
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 26817
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 26881
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 26945
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 27009
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 27073
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 27137
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 27201
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 27265
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 27329
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 27393
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 27457
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 27521
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 27585
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
