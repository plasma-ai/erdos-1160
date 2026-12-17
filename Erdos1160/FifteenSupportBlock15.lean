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

private def witnesses0_0 : List ℕ := [907, 37, 599, 7937, 557, 127, 31751, 0, 281, 15877, 73, 467, 2887, 79, 349, 397]

private theorem subinterval0_0 {n : ℕ} (hl : 31745 ≤ n) (hu : n < 31761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31745 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [3529, 15881, 1381, 2647, 6353, 2269, 10589, 11, 31769, 353, 31771, 47, 89, 15887, 41, 331]

private theorem subinterval0_16 {n : ℕ} (hl : 31761 ≤ n) (hu : n < 31777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31761 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [739, 15889, 107, 227, 521, 5297, 859, 137, 163, 691, 239, 883, 383, 2, 10597, 1987]

private theorem subinterval0_32 {n : ℕ} (hl : 31777 ≤ n) (hu : n < 31793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31777 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [31793, 757, 6359, 7949, 3533, 1223, 31799, 53, 59, 15901, 10601, 7951, 6361, 2, 1871, 71]

private theorem subinterval0_48 {n : ℕ} (hl : 31793 ≤ n) (hu : n < 31809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31793 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 31745 ≤ n) (hu : n < 31809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31761
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 31777
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 31793
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [461, 3181, 2447, 241, 1097, 15907, 101, 97, 31817, 5303, 677, 43, 10607, 2273, 263, 0]

private theorem subinterval1_0 {n : ℕ} (hl : 31809 ≤ n) (hu : n < 31825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31809 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [67, 15913, 3, 109, 4547, 1061, 229, 173, 131, 1447, 6367, 379, 79, 15919, 10613, 199]

private theorem subinterval1_16 {n : ℕ} (hl : 31825 ≤ n) (hu : n < 31841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31825 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [1873, 61, 4549, 419, 193, 15923, 31847, 1327, 31849, 13, 3539, 7963, 601, 5309, 277, 181]

private theorem subinterval1_32 {n : ℕ} (hl : 31841 ≤ n) (hu : n < 31857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31841 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [41, 937, 31859, 59, 211, 179, 43, 569, 6373, 113, 2897, 257, 3541, 3187, 157, 83]

private theorem subinterval1_48 {n : ℕ} (hl : 31857 ≤ n) (hu : n < 31873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31857 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 31809 ≤ n) (hu : n < 31873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31825
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 31841
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 31857
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [31873, 15937, 17, 613, 251, 2, 449, 797, 10627, 839, 31883, 2657, 911, 149, 1181, 1993]

private theorem subinterval2_0 {n : ℕ} (hl : 31873 ≤ n) (hu : n < 31889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31873 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [223, 1063, 31891, 67, 10631, 431, 6379, 443, 191, 389, 31, 29, 73, 409, 523, 997]

private theorem subinterval2_16 {n : ℕ} (hl : 31889 ≤ n) (hu : n < 31905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31889 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [709, 53, 31907, 2659, 1877, 3191, 967, 3989, 97, 197, 491, 101, 10639, 15959, 541, 0]

private theorem subinterval2_32 {n : ℕ} (hl : 31905 ≤ n) (hu : n < 31921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31905 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [233, 1451, 3547, 347, 1277, 313, 4561, 307, 367, 103, 863, 887, 2903, 2281, 2129, 499]

private theorem subinterval2_48 {n : ℕ} (hl : 31921 ≤ n) (hu : n < 31937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31921 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 31873 ≤ n) (hu : n < 31937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31889
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 31905
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 31921
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [293, 5323, 19, 1597, 1, 15971, 1879, 1, 6389, 15973, 463, 163, 743, 71, 359, 1997]

private theorem subinterval3_0 {n : ℕ} (hl : 31937 ≤ n) (hu : n < 31953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31937 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [10651, 1229, 83, 2663, 31957, 19, 67, 47, 1031, 761, 31963, 131, 2131, 1453, 2459, 37]

private theorem subinterval3_16 {n : ℕ} (hl : 31953 ≤ n) (hu : n < 31969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31953 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [4567, 139, 10657, 7993, 31973, 2, 1279, 571, 19, 271, 283, 41, 31981, 15991, 1523, 1999]

private theorem subinterval3_32 {n : ℕ} (hl : 31969 ≤ n) (hu : n < 31985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31969 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [6397, 1777, 1103, 727, 10663, 457, 31991, 43, 107, 941, 79, 421, 653, 5333, 2909, 1]

private theorem subinterval3_48 {n : ℕ} (hl : 31985 ≤ n) (hu : n < 32001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 31985 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 31937 ≤ n) (hu : n < 32001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31953
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 31969
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 31985
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [10667, 16001, 32003, 127, 173, 1231, 227, 4001, 32009, 97, 269, 151, 3557, 16007, 337, 0]

private theorem subinterval4_0 {n : ℕ} (hl : 32001 ≤ n) (hu : n < 32017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32001 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [317, 2287, 821, 1601, 71, 593, 1033, 4003, 61, 239, 32027, 157, 32029, 3203, 3559, 0]

private theorem subinterval4_16 {n : ℕ} (hl : 32017 ≤ n) (hu : n < 32033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32017 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [311, 281, 149, 8009, 181, 193, 199, 0, 1, 433, 971, 8011, 29, 109, 439, 2003]

private theorem subinterval4_32 {n : ℕ} (hl : 32033 ≤ n) (hu : n < 32049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32033 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [1187, 641, 32051, 2671, 241, 47, 2137, 4007, 32057, 137, 32059, 229, 10687, 41, 32063, 167]

private theorem subinterval4_48 {n : ℕ} (hl : 32049 ≤ n) (hu : n < 32065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32049 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 32001 ≤ n) (hu : n < 32065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32017
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 32033
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 32049
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [53, 16033, 509, 8017, 32069, 1069, 2467, 211, 10691, 79, 1283, 0, 32077, 373, 37, 401]

private theorem subinterval5_0 {n : ℕ} (hl : 32065 ≤ n) (hu : n < 32081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32065 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [4583, 5347, 32083, 617, 31, 263, 2917, 191, 32089, 3209, 563, 113, 479, 1783, 131, 59]

private theorem subinterval5_16 {n : ℕ} (hl : 32081 ≤ n) (hu : n < 32097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32081 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [823, 1459, 32099, 107, 683, 2293, 41, 4013, 6421, 5351, 331, 349, 139, 19, 197, 223]

private theorem subinterval5_32 {n : ℕ} (hl : 32097 ≤ n) (hu : n < 32113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32097 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [1889, 16057, 2141, 37, 32117, 101, 32119, 0, 83, 16061, 353, 2677, 257, 16063, 10709, 251]

private theorem subinterval5_48 {n : ℕ} (hl : 32113 ≤ n) (hu : n < 32129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32113 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 32065 ≤ n) (hu : n < 32129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32081
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 32097
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 32113
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [89, 2, 127, 277, 10711, 16067, 6427, 0, 4591, 16069, 3571, 1607, 32141, 487, 32143, 41]

private theorem subinterval6_0 {n : ℕ} (hl : 32129 ≤ n) (hu : n < 32145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32129 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [2143, 16073, 61, 47, 2473, 643, 1531, 4019, 79, 233, 109, 8039, 397, 2297, 32159, 67]

private theorem subinterval6_16 {n : ℕ} (hl : 32145 ≤ n) (hu : n < 32161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32145 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [1109, 1237, 151, 43, 919, 1787, 1693, 4021, 10723, 3217, 607, 383, 32173, 16087, 13, 2011]

private theorem subinterval6_32 {n : ℕ} (hl : 32161 ≤ n) (hu : n < 32177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32161 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [1399, 173, 4597, 1609, 631, 16091, 32183, 149, 157, 7, 10729, 619, 32189, 37, 32191, 503]

private theorem subinterval6_48 {n : ℕ} (hl : 32177 ≤ n) (hu : n < 32193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32177 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 32129 ≤ n) (hu : n < 32193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32145
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 32161
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 32177
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [1, 16097, 137, 2683, 2927, 947, 10733, 0, 2477, 1789, 32203, 97, 113, 16103, 107, 61]

private theorem subinterval7_0 {n : ℕ} (hl : 32193 ≤ n) (hu : n < 32209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32193 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [1039, 3221, 1193, 8053, 32213, 59, 379, 4027, 10739, 181, 101, 179, 4603, 16111, 467, 53]

private theorem subinterval7_16 {n : ℕ} (hl : 32209 ≤ n) (hu : n < 32225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32209 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [1289, 131, 67, 1151, 3581, 293, 193, 79, 32233, 227, 307, 8059, 32237, 199, 313, 31]

private theorem subinterval7_32 {n : ℕ} (hl : 32225 ≤ n) (hu : n < 32241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32225 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [977, 47, 1697, 2687, 6449, 701, 3583, 139, 271, 43, 32251, 733, 827, 16127, 6451, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 32241 ≤ n) (hu : n < 32257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32241 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 32193 ≤ n) (hu : n < 32257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32209
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 32225
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 32241
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [32257, 2, 10753, 1613, 32261, 283, 419, 109, 239, 73, 787, 2689, 61, 461, 347, 2017]

private theorem subinterval8_0 {n : ℕ} (hl : 32257 ≤ n) (hu : n < 32273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32257 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [547, 163, 1291, 8069, 53, 16139, 191, 269, 1699, 16141, 211, 1153, 587, 5381, 389, 1009]

private theorem subinterval8_16 {n : ℕ} (hl : 32273 ≤ n) (hu : n < 32289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32273 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [229, 3229, 659, 23, 751, 241, 2153, 367, 32297, 769, 32299, 19, 97, 521, 32303, 673]

private theorem subinterval8_32 {n : ℕ} (hl : 32289 ≤ n) (hu : n < 32305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32289 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [71, 557, 89, 197, 32309, 359, 409, 577, 10771, 151, 281, 2693, 1901, 113, 19, 101]

private theorem subinterval8_48 {n : ℕ} (hl : 32305 ≤ n) (hu : n < 32321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32305 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 32257 ≤ n) (hu : n < 32321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32273
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 32289
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 32305
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [32321, 5387, 32323, 8081, 431, 2309, 32327, 449, 2939, 61, 829, 137, 149, 317, 223, 47]

private theorem subinterval9_0 {n : ℕ} (hl : 32321 ≤ n) (hu : n < 32337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32321 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [3593, 37, 443, 0, 32341, 157, 10781, 311, 6469, 599, 4621, 8087, 263, 647, 173, 337]

private theorem subinterval9_16 {n : ℕ} (hl : 32337 ≤ n) (hu : n < 32353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32337 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [32353, 2311, 719, 8089, 131, 5393, 32359, 809, 67, 1471, 32363, 31, 6473, 16183, 10789, 1]

private theorem subinterval9_32 {n : ℕ} (hl : 32353 ≤ n) (hu : n < 32369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32353 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [32369, 83, 32371, 8093, 109, 16187, 37, 71, 32377, 16189, 251, 1619, 32381, 257, 53, 23]

private theorem subinterval9_48 {n : ℕ} (hl : 32369 ≤ n) (hu : n < 32385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32369 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 32321 ≤ n) (hu : n < 32385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32337
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 32353
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 32369
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [127, 16193, 233, 2699, 661, 79, 61, 4049, 1117, 5399, 31, 89, 10799, 167, 181, 0]

private theorem subinterval10_0 {n : ℕ} (hl : 32385 ≤ n) (hu : n < 32401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32385 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [32401, 953, 1543, 8101, 6481, 491, 1409, 4051, 277, 463, 32411, 37, 32413, 853, 2161, 1013]

private theorem subinterval10_16 {n : ℕ} (hl : 32401 ≤ n) (hu : n < 32417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32401 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [421, 1801, 1907, 1621, 107, 43, 32423, 193, 1297, 523, 1201, 67, 32429, 47, 113, 2027]

private theorem subinterval10_32 {n : ℕ} (hl : 32417 ≤ n) (hu : n < 32433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32417 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [569, 16217, 499, 53, 199, 331, 983, 811, 32441, 5407, 32443, 8111, 103, 16223, 457, 1]

private theorem subinterval10_48 {n : ℕ} (hl : 32433 ≤ n) (hu : n < 32449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32433 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 32385 ≤ n) (hu : n < 32449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32401
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 32417
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 32433
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [877, 59, 373, 61, 83, 601, 6491, 4057, 349, 16229, 4637, 541, 227, 16231, 3607, 2029]

private theorem subinterval11_0 {n : ℕ} (hl : 32449 ≤ n) (hu : n < 32465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32449 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [151, 773, 32467, 8117, 137, 191, 1709, 41, 4639, 1249, 433, 353, 691, 5413, 32479, 29]

private theorem subinterval11_16 {n : ℕ} (hl : 32465 ≤ n) (hu : n < 32481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32465 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [401, 149, 2953, 2707, 89, 439, 17, 131, 613, 2, 32491, 8123, 10831, 211, 97, 677]

private theorem subinterval11_32 {n : ℕ} (hl : 32481 ≤ n) (hu : n < 32497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32481 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [32497, 16249, 157, 1, 4643, 5417, 32503, 239, 197, 16253, 32507, 43, 59, 3251, 10837, 1]

private theorem subinterval11_48 {n : ℕ} (hl : 32497 ≤ n) (hu : n < 32513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32497 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 32449 ≤ n) (hu : n < 32513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32465
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 32481
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 32497
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [61, 5419, 929, 739, 3613, 229, 1049, 271, 1913, 101, 293, 173, 1301, 139, 2957, 107]

private theorem subinterval12_0 {n : ℕ} (hl : 32513 ≤ n) (hu : n < 32529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32513 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [1549, 3253, 32531, 2711, 32533, 16267, 241, 83, 32537, 29, 2503, 1627, 10847, 307, 4649, 113]

private theorem subinterval12_16 {n : ℕ} (hl : 32529 ≤ n) (hu : n < 32545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32529 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [283, 16273, 571, 103, 269, 31, 757, 313, 3617, 397, 383, 2713, 4651, 223, 10853, 37]

private theorem subinterval12_32 {n : ℕ} (hl : 32545 ≤ n) (hu : n < 32561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32545 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [32561, 67, 32563, 1163, 167, 857, 1123, 59, 32569, 3257, 47, 479, 32573, 89, 1303, 509]

private theorem subinterval12_48 {n : ℕ} (hl : 32561 ≤ n) (hu : n < 32577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32561 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 32513 ≤ n) (hu : n < 32577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32529
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 32545
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 32561
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [10859, 179, 32579, 181, 1051, 1481, 10861, 4073, 19, 5431, 32587, 8147, 71, 3259, 109, 97]

private theorem subinterval13_0 {n : ℕ} (hl : 32577 ≤ n) (hu : n < 32593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32577 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [2963, 379, 53, 281, 881, 1811, 4657, 163, 10867, 16301, 32603, 0, 6521, 137, 3623, 1019]

private theorem subinterval13_16 {n : ℕ} (hl : 32593 ≤ n) (hu : n < 32609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32593 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [32609, 1087, 32611, 263, 1553, 709, 593, 151, 193, 347, 131, 233, 32621, 5437, 101, 2039]

private theorem subinterval13_32 {n : ℕ} (hl : 32609 ≤ n) (hu : n < 32625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32609 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [29, 1483, 79, 2719, 487, 251, 149, 4079, 32633, 37, 107, 199, 43, 16319, 257, 0]

private theorem subinterval13_48 {n : ℕ} (hl : 32625 ≤ n) (hu : n < 32641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32625 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 32577 ≤ n) (hu : n < 32641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32593
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 32609
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 32625
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [4663, 859, 31, 8161, 6529, 5441, 32647, 53, 10883, 653, 317, 907, 32653, 563, 311, 157]

private theorem subinterval14_0 {n : ℕ} (hl : 32641 ≤ n) (hu : n < 32657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32641 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [113, 5443, 2969, 71, 191, 2333, 367, 1361, 139, 16333, 10889, 8167, 359, 2, 883, 1021]

private theorem subinterval14_16 {n : ℕ} (hl : 32657 ≤ n) (hu : n < 32673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32657 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [10891, 17, 1307, 389, 797, 16339, 3631, 43, 2971, 419, 29, 8171, 2179, 277, 32687, 227]

private theorem subinterval14_32 {n : ℕ} (hl : 32673 ≤ n) (hu : n < 32689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32673 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [337, 467, 641, 743, 32693, 5449, 503, 67, 173, 16349, 1721, 109, 617, 197, 991, 73]

private theorem subinterval14_48 {n : ℕ} (hl : 32689 ≤ n) (hu : n < 32705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32689 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 32641 ≤ n) (hu : n < 32705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32657
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 32673
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 32689
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [211, 79, 32707, 37, 10903, 3271, 4673, 47, 32713, 1487, 727, 8179, 32717, 41, 32719, 409]

private theorem subinterval15_0 {n : ℕ} (hl : 32705 ≤ n) (hu : n < 32721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32705 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [839, 16361, 761, 101, 17, 16363, 10909, 4091, 1423, 1091, 461, 167, 3637, 1259, 6547, 0]

private theorem subinterval15_16 {n : ℕ} (hl : 32721 ≤ n) (hu : n < 32737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32721 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [1723, 16369, 1559, 1637, 1129, 107, 239, 4093, 59, 2339, 229, 2729, 32749, 131, 1213, 89]

private theorem subinterval15_32 {n : ℕ} (hl : 32737 ≤ n) (hu : n < 32753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32737 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [4679, 103, 6551, 431, 179, 1489, 47, 0, 1, 16381, 163, 8191, 6553, 127, 151]

private theorem subinterval15_48 {n : ℕ} (hl : 32753 ≤ n) (hu : n < 32768)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 32753 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 32705 ≤ n) (hu : n < 32768)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 32721
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 32737
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 32753
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_15 {n : ℕ} (hl : 31745 ≤ n) (hu : n < 32768)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 31809
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 31873
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 31937
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 32001
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 32065
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 32129
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 32193
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 32257
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 32321
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 32385
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 32449
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 32513
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 32577
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 32641
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 32705
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
