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

private def witnesses0_0 : List ℕ := [521, 479, 1747, 0, 4243, 14851, 9901, 79, 457, 4951, 487, 1061, 3301, 2971, 73, 619]

private theorem subinterval0_0 {n : ℕ} (hl : 29697 ≤ n) (hu : n < 29713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29697 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [691, 179, 283, 19, 29717, 127, 263, 743, 9907, 193, 29723, 2477, 41, 167, 367, 929]

private theorem subinterval0_16 {n : ℕ} (hl : 29713 ≤ n) (hu : n < 29729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29713 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [137, 991, 2287, 7433, 53, 14867, 313, 59, 227, 14869, 431, 1487, 29741, 4957, 607, 11]

private theorem subinterval0_32 {n : ℕ} (hl : 29729 ≤ n) (hu : n < 29745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29729 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [661, 139, 197, 67, 419, 2, 211, 3719, 29753, 29, 541, 173, 109, 14879, 29759, 0]

private theorem subinterval0_48 {n : ℕ} (hl : 29745 ≤ n) (hu : n < 29761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29745 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 29697 ≤ n) (hu : n < 29761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29713
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 29729
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 29745
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [29761, 647, 3307, 1063, 5953, 41, 103, 1, 9923, 229, 4253, 827, 1567, 14887, 397, 1861]

private theorem subinterval1_0 {n : ℕ} (hl : 29761 ≤ n) (hu : n < 29777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29761 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [2707, 709, 307, 1489, 1103, 14891, 79, 73, 37, 281, 9929, 677, 29789, 331, 1, 19]

private theorem subinterval1_16 {n : ℕ} (hl : 29777 ≤ n) (hu : n < 29793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29777 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [9931, 14897, 101, 191, 359, 317, 43, 149, 1753, 4967, 29803, 7451, 1987, 2129, 727, 0]

private theorem subinterval1_32 {n : ℕ} (hl : 29793 ≤ n) (hu : n < 29809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29793 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [2293, 271, 523, 257, 4259, 4969, 89, 3727, 3313, 877, 29819, 71, 2711, 37, 9941, 233]

private theorem subinterval1_48 {n : ℕ} (hl : 29809 ≤ n) (hu : n < 29825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29809 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 29761 ≤ n) (hu : n < 29825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29777
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 29793
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 29809
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [1193, 1657, 4261, 7457, 163, 157, 1297, 113, 29833, 2131, 17, 7459, 29837, 4973, 563, 373]

private theorem subinterval2_0 {n : ℕ} (hl : 29825 ≤ n) (hu : n < 29841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29825 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [29, 347, 2713, 829, 127, 14923, 9949, 41, 1571, 199, 29851, 439, 107, 59, 853, 311]

private theorem subinterval2_16 {n : ℕ} (hl : 29841 ≤ n) (hu : n < 29857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29841 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [409, 14929, 269, 1493, 2297, 79, 29863, 3733, 181, 137, 29867, 131, 251, 103, 3319, 1867]

private theorem subinterval2_32 {n : ℕ} (hl : 29857 ≤ n) (hu : n < 29873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29857 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [29873, 383, 239, 97, 433, 14939, 29879, 83, 29881, 223, 1423, 241, 139, 293, 19, 467]

private theorem subinterval2_48 {n : ℕ} (hl : 29873 ≤ n) (hu : n < 29889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29873 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 29825 ≤ n) (hu : n < 29889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29841
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 29857
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 29873
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [41, 2, 421, 53, 179, 14947, 1993, 101, 4271, 151, 1031, 23, 9967, 14951, 1759, 89]

private theorem subinterval3_0 {n : ℕ} (hl : 29889 ≤ n) (hu : n < 29905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29889 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [5981, 787, 3323, 7477, 2719, 997, 4273, 3739, 59, 14957, 193, 277, 29917, 2137, 9973, 17]

private theorem subinterval3_16 {n : ℕ} (hl : 29905 ≤ n) (hu : n < 29921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29905 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [29921, 4987, 1301, 7481, 19, 1151, 29927, 29, 1, 73, 907, 1069, 809, 1663, 5987, 1871]

private theorem subinterval3_32 {n : ℕ} (hl : 29921 ≤ n) (hu : n < 29937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29921 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [587, 14969, 47, 499, 379, 1361, 1109, 197, 113, 31, 29947, 7487, 149, 599, 491, 0]

private theorem subinterval3_48 {n : ℕ} (hl : 29937 ≤ n) (hu : n < 29953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29937 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 29889 ≤ n) (hu : n < 29953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29905
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 29921
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 29937
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [389, 881, 1997, 7489, 1033, 4993, 29959, 107, 3329, 211, 83, 227, 461, 14983, 1427, 1873]

private theorem subinterval4_0 {n : ℕ} (hl : 29953 ≤ n) (hu : n < 29969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29953 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [1303, 37, 43, 127, 103, 2141, 109, 1249, 967, 1153, 3331, 1499, 4283, 263, 29983, 937]

private theorem subinterval4_16 {n : ℕ} (hl : 29969 ≤ n) (hu : n < 29985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29969 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [1999, 47, 191, 0, 29989, 2999, 769, 163, 337, 4999, 857, 7499, 101, 283, 229, 0]

private theorem subinterval4_32 {n : ℕ} (hl : 29985 ≤ n) (hu : n < 30001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 29985 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [1579, 2143, 137, 577, 353, 1667, 811, 31, 1429, 3001, 30011, 41, 30013, 349, 29, 67]

private theorem subinterval4_48 {n : ℕ} (hl : 30001 ≤ n) (hu : n < 30017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30001 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 29953 ≤ n) (hu : n < 30017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29969
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 29985
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 30001
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [2309, 5003, 2729, 79, 10007, 883, 4289, 139, 1201, 15013, 10009, 7507, 30029, 2, 509, 1877]

private theorem subinterval5_0 {n : ℕ} (hl : 30017 ≤ n) (hu : n < 30033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30017 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [71, 15017, 6007, 2503, 613, 653, 31, 751, 2731, 1669, 2311, 37, 2003, 181, 30047, 313]

private theorem subinterval5_16 {n : ℕ} (hl : 30033 ≤ n) (hu : n < 30049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30033 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [199, 601, 53, 683, 733, 5009, 6011, 13, 233, 113, 30059, 167, 1307, 15031, 911, 1879]

private theorem subinterval5_32 {n : ℕ} (hl : 30049 ≤ n) (hu : n < 30065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30049 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [859, 5011, 281, 7517, 257, 97, 30071, 179, 61, 1367, 401, 103, 1583, 557, 4297, 47]

private theorem subinterval5_48 {n : ℕ} (hl : 30065 ≤ n) (hu : n < 30081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30065 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 30017 ≤ n) (hu : n < 30081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30033
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 30049
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 30065
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [271, 89, 449, 109, 547, 307, 3343, 3761, 30089, 59, 30091, 7523, 1433, 367, 463, 19]

private theorem subinterval6_0 {n : ℕ} (hl : 30081 ≤ n) (hu : n < 30097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30081 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [30097, 149, 127, 43, 971, 173, 30103, 71, 223, 15053, 23, 193, 30109, 3011, 10037, 941]

private theorem subinterval6_16 {n : ℕ} (hl : 30097 ≤ n) (hu : n < 30113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30097 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [30113, 239, 317, 7529, 10039, 11, 30119, 251, 331, 15061, 3347, 443, 241, 5021, 641, 269]

private theorem subinterval6_32 {n : ℕ} (hl : 30113 ≤ n) (hu : n < 30129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30113 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [83, 131, 1039, 31, 30133, 61, 41, 3767, 30137, 5023, 30139, 137, 197, 2153, 701, 157]

private theorem subinterval6_48 {n : ℕ} (hl : 30129 ≤ n) (hu : n < 30145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30129 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 30081 ≤ n) (hu : n < 30145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30097
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 30113
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 30129
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [6029, 15073, 773, 7537, 73, 67, 2741, 3769, 19, 15077, 163, 359, 569, 887, 1117, 29]

private theorem subinterval7_0 {n : ℕ} (hl : 30145 ≤ n) (hu : n < 30161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30145 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [30161, 457, 139, 7541, 2011, 15083, 311, 419, 30169, 431, 113, 397, 211, 107, 71, 41]

private theorem subinterval7_16 {n : ℕ} (hl : 30161 ≤ n) (hu : n < 30177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30161 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [479, 191, 293, 503, 30181, 15091, 10061, 11, 6037, 43, 30187, 7547, 347, 3019, 227, 0]

private theorem subinterval7_32 {n : ℕ} (hl : 30177 ≤ n) (hu : n < 30193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30177 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [277, 487, 61, 7549, 30197, 719, 101, 151, 10067, 15101, 30203, 839, 863, 1373, 10069, 59]

private theorem subinterval7_48 {n : ℕ} (hl : 30193 ≤ n) (hu : n < 30209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30193 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 30145 ≤ n) (hu : n < 30209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30161
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 30177
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 30193
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [1777, 53, 30211, 83, 373, 15107, 6043, 1259, 67, 521, 1439, 1511, 643, 73, 30223, 1889]

private theorem subinterval8_0 {n : ℕ} (hl : 30209 ≤ n) (hu : n < 30225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30209 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [31, 127, 181, 229, 43, 3023, 3359, 3779, 617, 5039, 6047, 7559, 10079, 1163, 2749, 0]

private theorem subinterval8_16 {n : ℕ} (hl : 30225 ≤ n) (hu : n < 30241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30225 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [30241, 15121, 593, 7561, 263, 2, 149, 199, 3361, 2, 179, 2521, 30253, 2161, 2017, 31]

private theorem subinterval8_32 {n : ℕ} (hl : 30241 ≤ n) (hu : n < 30257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30241 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [383, 2, 30259, 89, 131, 15131, 571, 97, 6053, 409, 59, 47, 30269, 1009, 30271, 1]

private theorem subinterval8_48 {n : ℕ} (hl : 30257 ≤ n) (hu : n < 30273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30257 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 30209 ≤ n) (hu : n < 30273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30225
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 30241
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 30257
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [10091, 15137, 173, 1, 137, 15139, 10093, 757, 283, 103, 2753, 113, 673, 797, 977, 631]

private theorem subinterval9_0 {n : ℕ} (hl : 30273 ≤ n) (hu : n < 30289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30273 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [4327, 233, 439, 7573, 30293, 17, 83, 541, 10099, 15149, 739, 101, 193, 139, 37, 947]

private theorem subinterval9_16 {n : ℕ} (hl : 30289 ≤ n) (hu : n < 30305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30289 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [29, 5051, 30307, 7577, 10103, 433, 1783, 421, 30313, 659, 47, 53, 71, 163, 30319, 379]

private theorem subinterval9_32 {n : ℕ} (hl : 30305 ≤ n) (hu : n < 30321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30305 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [1123, 15161, 30323, 1, 1213, 257, 919, 223, 2333, 337, 619, 7583, 10111, 523, 6067, 79]

private theorem subinterval9_48 {n : ℕ} (hl : 30321 ≤ n) (hu : n < 30337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30321 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 30273 ≤ n) (hu : n < 30337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30289
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 30305
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 30321
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [1319, 197, 3371, 37, 30341, 389, 1597, 3793, 5, 15173, 30347, 281, 89, 607, 151, 271]

private theorem subinterval10_0 {n : ℕ} (hl : 30337 ≤ n) (hu : n < 30353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30337 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [239, 5059, 467, 7589, 3373, 353, 4337, 0, 313, 47, 349, 7591, 6073, 241, 30367, 73]

private theorem subinterval10_16 {n : ℕ} (hl : 30353 ≤ n) (hu : n < 30369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30353 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [191, 3037, 251, 2531, 4339, 15187, 1, 3797, 821, 83, 1787, 31, 41, 1381, 1321, 211]

private theorem subinterval10_32 {n : ℕ} (hl : 30369 ≤ n) (hu : n < 30385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30369 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [103, 15193, 1447, 107, 30389, 1013, 30391, 131, 307, 167, 6079, 149, 269, 15199, 10133, 0]

private theorem subinterval10_48 {n : ℕ} (hl : 30385 ≤ n) (hu : n < 30401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30385 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 30337 ≤ n) (hu : n < 30401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30353
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 30369
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 30385
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [101, 563, 30403, 691, 2027, 661, 2339, 181, 647, 3041, 109, 7603, 1789, 137, 79, 1901]

private theorem subinterval11_0 {n : ℕ} (hl : 30401 ≤ n) (hu : n < 30417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30401 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [10139, 227, 1601, 0, 1049, 53, 10141, 3803, 1217, 461, 30427, 7607, 23, 179, 30431, 317]

private theorem subinterval11_16 {n : ℕ} (hl : 30417 ≤ n) (hu : n < 30433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30417 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [2341, 15217, 2029, 1087, 2767, 89, 499, 761, 139, 491, 4349, 59, 6089, 1171, 199, 173]

private theorem subinterval11_32 {n : ℕ} (hl : 30433 ≤ n) (hu : n < 30449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30433 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [30449, 2, 823, 331, 10151, 15227, 6091, 47, 229, 157, 71, 1523, 367, 5077, 743, 17]

private theorem subinterval11_48 {n : ℕ} (hl : 30449 ≤ n) (hu : n < 30465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30449 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 30401 ≤ n) (hu : n < 30465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30417
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 30433
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 30449
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [677, 15233, 30467, 2539, 30469, 277, 1451, 293, 983, 1693, 53, 401, 10159, 311, 1051, 127]

private theorem subinterval12_0 {n : ℕ} (hl : 30465 ≤ n) (hu : n < 30481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30465 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [163, 15241, 1129, 7621, 67, 5081, 709, 103, 10163, 3049, 30491, 1, 30493, 193, 107, 953]

private theorem subinterval12_16 {n : ℕ} (hl : 30481 ≤ n) (hu : n < 30497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30481 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [30497, 23, 4357, 61, 3389, 151, 59, 31, 6101, 2179, 10169, 263, 30509, 113, 2347, 1907]

private theorem subinterval12_32 {n : ℕ} (hl : 30497 ≤ n) (hu : n < 30513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30497 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [1453, 73, 359, 2543, 30517, 15259, 3391, 109, 1327, 5087, 233, 587, 37, 15263, 89, 53]

private theorem subinterval12_48 {n : ℕ} (hl : 30513 ≤ n) (hu : n < 30529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30513 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 30465 ≤ n) (hu : n < 30529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30481
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 30497
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 30513
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [30529, 71, 10177, 449, 1607, 727, 197, 347, 29, 15269, 30539, 509, 4363, 15271, 10181, 83]

private theorem subinterval13_0 {n : ℕ} (hl : 30529 ≤ n) (hu : n < 30545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30529 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [149, 1697, 2777, 1091, 599, 47, 223, 67, 30553, 15277, 97, 7639, 30557, 463, 30559, 191]

private theorem subinterval13_16 {n : ℕ} (hl : 30545 ≤ n) (hu : n < 30561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30545 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [167, 59, 2351, 283, 6113, 31, 443, 3821, 397, 1019, 1609, 7643, 79, 15287, 1223, 0]

private theorem subinterval13_32 {n : ℕ} (hl : 30561 ≤ n) (hu : n < 30577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30561 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [30577, 15289, 10193, 139, 577, 1699, 257, 3823, 2039, 373, 419, 2549, 181, 23, 103, 239]

private theorem subinterval13_48 {n : ℕ} (hl : 30577 ≤ n) (hu : n < 30593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30577 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 30529 ≤ n) (hu : n < 30593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30545
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 30561
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 30577
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [30593, 5099, 211, 7649, 47, 15299, 827, 0, 431, 107, 3, 1093, 6121, 5101, 241, 1913]

private theorem subinterval14_0 {n : ℕ} (hl : 30593 ≤ n) (hu : n < 30609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30593 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [179, 3061, 4373, 2551, 23, 15307, 157, 89, 1801, 2, 457, 1531, 173, 251, 271, 0]

private theorem subinterval14_16 {n : ℕ} (hl : 30609 ≤ n) (hu : n < 30625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30609 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [1, 15313, 83, 31, 281, 1021, 30631, 547, 10211, 53, 557, 37, 30637, 15319, 1459, 383]

private theorem subinterval14_32 {n : ℕ} (hl : 30625 ≤ n) (hu : n < 30641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30625 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [2357, 5107, 30643, 163, 227, 199, 1613, 1277, 30649, 613, 601, 97, 151, 131, 6131, 479]

private theorem subinterval14_48 {n : ℕ} (hl : 30641 ≤ n) (hu : n < 30657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30641 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 30593 ≤ n) (hu : n < 30657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30609
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 30625
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 30641
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [929, 15329, 43, 73, 30661, 15331, 3407, 3833, 6133, 269, 337, 41, 10223, 3067, 30671, 0]

private theorem subinterval15_0 {n : ℕ} (hl : 30657 ≤ n) (hu : n < 30673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30657 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [829, 313, 409, 7669, 30677, 5113, 2789, 59, 487, 29, 503, 2557, 17, 229, 193, 137]

private theorem subinterval15_16 {n : ℕ} (hl : 30673 ≤ n) (hu : n < 30689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30673 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [30689, 31, 653, 7673, 787, 149, 877, 1279, 30697, 15349, 379, 307, 2791, 43, 30703, 101]

private theorem subinterval15_32 {n : ℕ} (hl : 30689 ≤ n) (hu : n < 30705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30689 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [89, 1181, 30707, 853, 107, 83, 353, 349, 30713, 5119, 6143, 1097, 3413, 15359, 139, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 30705 ≤ n) (hu : n < 30721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 30705 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 30657 ≤ n) (hu : n < 30721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 30673
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 30689
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 30705
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_13 {n : ℕ} (hl : 29697 ≤ n) (hu : n < 30721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 29761
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 29825
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 29889
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 29953
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 30017
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 30081
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 30145
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 30209
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 30273
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 30337
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 30401
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 30465
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 30529
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 30593
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 30657
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
