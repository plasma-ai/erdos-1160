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

private def witnesses0_0 : List ℕ := [25601, 251, 25603, 173, 569, 59, 883, 97, 25609, 197, 8537, 337, 3659, 1423, 109, 1601]

private theorem subinterval0_0 {n : ℕ} (hl : 25601 ≤ n) (hu : n < 25617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25601 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [8539, 12809, 137, 61, 25621, 557, 73, 3203, 41, 4271, 523, 149, 8543, 233, 71, 89]

private theorem subinterval0_16 {n : ℕ} (hl : 25617 ≤ n) (hu : n < 25633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25617 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [25633, 1831, 1709, 29, 827, 4273, 25639, 641, 37, 12821, 25643, 2137, 223, 12823, 103, 229]

private theorem subinterval0_32 {n : ℕ} (hl : 25633 ≤ n) (hu : n < 25649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25633 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [1973, 19, 227, 53, 503, 127, 733, 1069, 25657, 12829, 2851, 1283, 383, 47, 2333, 401]

private theorem subinterval0_48 {n : ℕ} (hl : 25649 ≤ n) (hu : n < 25665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25649 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 25601 ≤ n) (hu : n < 25665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25617
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 25633
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 25649
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [59, 313, 25667, 31, 193, 151, 199, 3209, 25673, 389, 79, 131, 317, 347, 25679, 107]

private theorem subinterval1_0 {n : ℕ} (hl : 25665 ≤ n) (hu : n < 25681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25665 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [421, 12841, 1223, 6421, 467, 1427, 1511, 19, 8563, 367, 1117, 2141, 25693, 443, 571, 73]

private theorem subinterval1_16 {n : ℕ} (hl : 25681 ≤ n) (hu : n < 25697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25681 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [3671, 4283, 829, 257, 659, 181, 25703, 0, 97, 12853, 41, 6427, 547, 857, 3673, 1607]

private theorem subinterval1_32 {n : ℕ} (hl : 25697 ≤ n) (hu : n < 25713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25697 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [2857, 43, 139, 2143, 25717, 167, 8573, 643, 89, 1429, 887, 109, 3, 677, 1979, 67]

private theorem subinterval1_48 {n : ℕ} (hl : 25713 ≤ n) (hu : n < 25729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25713 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 25665 ≤ n) (hu : n < 25729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25681
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 25697
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 25713
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [2339, 83, 953, 919, 25733, 4289, 5147, 3217, 373, 757, 3677, 0, 25741, 211, 8581, 1609]

private theorem subinterval2_0 {n : ℕ} (hl : 25729 ≤ n) (hu : n < 25745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25729 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [271, 613, 25747, 157, 2861, 103, 2341, 37, 283, 163, 101, 137, 599, 53, 25759, 0]

private theorem subinterval2_16 {n : ℕ} (hl : 25745 ≤ n) (hu : n < 25761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25745 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [277, 1171, 25763, 19, 5153, 991, 409, 3221, 353, 859, 25771, 379, 71, 263, 1031, 179]

private theorem subinterval2_32 {n : ℕ} (hl : 25761 ≤ n) (hu : n < 25777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25761 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [173, 12889, 661, 1289, 127, 4297, 59, 293, 191, 12893, 241, 307, 41, 2579, 8597, 1]

private theorem subinterval2_48 {n : ℕ} (hl : 25777 ≤ n) (hu : n < 25793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25777 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 25729 ≤ n) (hu : n < 25793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25745
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 25761
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 25777
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [25793, 1433, 67, 6449, 8599, 12899, 25799, 43, 25801, 97, 61, 6451, 397, 23, 197, 1613]

private theorem subinterval3_0 {n : ℕ} (hl : 25793 ≤ n) (hu : n < 25809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25793 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [1229, 89, 487, 239, 311, 12907, 1721, 461, 2347, 331, 25819, 1291, 151, 12911, 31, 269]

private theorem subinterval3_16 {n : ℕ} (hl : 25809 ≤ n) (hu : n < 25825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25809 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [1033, 349, 8609, 587, 1123, 2, 1987, 3229, 109, 12917, 5167, 2153, 3691, 12919, 29, 17]

private theorem subinterval3_32 {n : ℕ} (hl : 25825 ≤ n) (hu : n < 25841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25825 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [25841, 73, 601, 71, 1723, 12923, 25847, 359, 25849, 47, 1231, 281, 251, 139, 5171, 101]

private theorem subinterval3_48 {n : ℕ} (hl : 25841 ≤ n) (hu : n < 25857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25841 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 25793 ≤ n) (hu : n < 25857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25809
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 25825
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 25841
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [17, 1847, 1361, 431, 2351, 193, 233, 61, 739, 479, 25867, 223, 8623, 199, 631, 0]

private theorem subinterval4_0 {n : ℕ} (hl : 25857 ≤ n) (hu : n < 25873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25857 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [25873, 761, 23, 6469, 229, 227, 3697, 647, 8627, 12941, 181, 719, 167, 2, 8629, 809]

private theorem subinterval4_16 {n : ℕ} (hl : 25873 ≤ n) (hu : n < 25889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25873 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [25889, 863, 1523, 6473, 137, 107, 5179, 83, 47, 563, 97, 37, 439, 1439, 25903, 1619]

private theorem subinterval4_32 {n : ℕ} (hl : 25889 ≤ n) (hu : n < 25905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25889 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [157, 12953, 3701, 127, 1993, 2591, 2879, 79, 25913, 617, 73, 31, 163, 12959, 25919, 0]

private theorem subinterval4_48 {n : ℕ} (hl : 25905 ≤ n) (hu : n < 25921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25905 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 25857 ≤ n) (hu : n < 25921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25873
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 25889
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 25905
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [1, 997, 8641, 6481, 61, 149, 2357, 463, 67, 2593, 25931, 2161, 25933, 12967, 19, 1621]

private theorem subinterval5_0 {n : ℕ} (hl : 25921 ≤ n) (hu : n < 25937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25921 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [701, 131, 25939, 1297, 8647, 109, 25943, 47, 5189, 12973, 1, 499, 337, 173, 25951, 811]

private theorem subinterval5_16 {n : ℕ} (hl : 25937 ≤ n) (hu : n < 25953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25937 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [211, 683, 179, 103, 257, 12979, 509, 59, 1997, 4327, 3709, 6491, 577, 12983, 1129, 541]

private theorem subinterval5_32 {n : ℕ} (hl : 25953 ≤ n) (hu : n < 25969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25953 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [25969, 53, 787, 151, 1367, 37, 1039, 191, 1237, 419, 313, 433, 25981, 1181, 2887, 29]

private theorem subinterval5_48 {n : ℕ} (hl : 25969 ≤ n) (hu : n < 25985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25969 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 25921 ≤ n) (hu : n < 25985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25937
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 25953
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 25969
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [5197, 71, 1999, 89, 8663, 113, 79, 1, 139, 317, 1733, 97, 25997, 619, 25999, 0]

private theorem subinterval6_0 {n : ℕ} (hl : 25985 ≤ n) (hu : n < 26001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25985 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [107, 13001, 26003, 197, 743, 13003, 8669, 3251, 839, 2, 19, 929, 29, 13007, 43, 271]

private theorem subinterval6_16 {n : ℕ} (hl : 26001 ≤ n) (hu : n < 26017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26001 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [26017, 13009, 59, 1301, 26021, 4337, 491, 3253, 347, 11, 1531, 241, 26029, 137, 8677, 1627]

private theorem subinterval6_32 {n : ℕ} (hl : 26017 ≤ n) (hu : n < 26033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26017 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [3719, 4339, 127, 283, 263, 277, 2003, 0, 26041, 449, 8681, 383, 5209, 1447, 7, 37]

private theorem subinterval6_48 {n : ℕ} (hl : 26033 ≤ n) (hu : n < 26049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26033 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 25985 ≤ n) (hu : n < 26049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26001
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 26017
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 26033
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [457, 521, 239, 167, 26053, 1861, 193, 3257, 367, 101, 103, 1303, 73, 157, 389, 181]

private theorem subinterval7_0 {n : ℕ} (hl : 26049 ≤ n) (hu : n < 26065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26049 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [401, 13033, 8689, 1, 199, 79, 31, 3259, 2897, 13037, 149, 53, 293, 59, 8693, 163]

private theorem subinterval7_16 {n : ℕ} (hl : 26065 ≤ n) (hu : n < 26081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26065 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [2371, 23, 26083, 6521, 47, 13043, 1373, 1087, 3727, 2609, 223, 593, 269, 4349, 307, 233]

private theorem subinterval7_32 {n : ℕ} (hl : 26081 ≤ n) (hu : n < 26097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26081 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [8699, 13049, 26099, 0, 607, 421, 113, 251, 227, 229, 26107, 107, 967, 373, 26111, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 26097 ≤ n) (hu : n < 26113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26097 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 26049 ≤ n) (hu : n < 26113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26065
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 26081
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 26097
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [26113, 1187, 1741, 6529, 41, 1451, 26119, 653, 8707, 353, 173, 311, 19, 13063, 2903, 71]

private theorem subinterval8_0 {n : ℕ} (hl : 26113 ≤ n) (hu : n < 26129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26113 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [53, 67, 3733, 139, 281, 179, 5227, 1, 443, 1867, 8713, 1307, 26141, 4357, 2011, 43]

private theorem subinterval8_16 {n : ℕ} (hl : 26129 ≤ n) (hu : n < 26145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26129 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [83, 769, 2377, 2179, 331, 523, 379, 467, 26153, 1453, 5231, 503, 8719, 41, 101, 109]

private theorem subinterval8_32 {n : ℕ} (hl : 26145 ≤ n) (hu : n < 26161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26145 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [26161, 127, 17, 211, 5233, 89, 191, 3271, 61, 2617, 26171, 727, 3739, 569, 349, 409]

private theorem subinterval8_48 {n : ℕ} (hl : 26161 ≤ n) (hu : n < 26177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26161 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 26113 ≤ n) (hu : n < 26177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26129
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 26145
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 26161
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [26177, 4363, 557, 1, 2909, 53, 26183, 1091, 5237, 13093, 29, 6547, 26189, 97, 2381, 1637]

private theorem subinterval9_0 {n : ℕ} (hl : 26177 ≤ n) (hu : n < 26193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26177 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [8731, 1871, 31, 59, 67, 13099, 71, 131, 197, 397, 26203, 6551, 1747, 13103, 359, 0]

private theorem subinterval9_16 {n : ℕ} (hl : 26193 ≤ n) (hu : n < 26209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26193 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [26209, 2621, 8737, 6553, 2383, 257, 107, 113, 971, 13109, 167, 23, 2017, 1873, 8741, 149]

private theorem subinterval9_32 {n : ℕ} (hl : 26209 ≤ n) (hu : n < 26225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26209 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [1049, 47, 26227, 83, 1249, 61, 1543, 1093, 709, 1009, 53, 937, 26237, 4373, 1381, 41]

private theorem subinterval9_48 {n : ℕ} (hl : 26225 ≤ n) (hu : n < 26241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26225 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 26177 ≤ n) (hu : n < 26241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26193
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 26209
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 26225
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [8747, 13121, 163, 0, 181, 1193, 673, 193, 26249, 2, 26251, 6563, 2917, 13127, 89, 547]

private theorem subinterval10_0 {n : ℕ} (hl : 26241 ≤ n) (hu : n < 26257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26241 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [31, 691, 8753, 101, 26261, 1459, 26263, 67, 103, 571, 26267, 199, 241, 71, 139, 821]

private theorem subinterval10_16 {n : ℕ} (hl : 26257 ≤ n) (hu : n < 26273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26257 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [47, 151, 1051, 6569, 461, 1877, 2389, 73, 641, 773, 8761, 6571, 751, 337, 271, 53]

private theorem subinterval10_32 {n : ℕ} (hl : 26273 ≤ n) (hu : n < 26289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26273 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [127, 239, 431, 313, 26293, 13147, 1753, 173, 26297, 487, 13, 263, 797, 13151, 907, 137]

private theorem subinterval10_48 {n : ℕ} (hl : 26289 ≤ n) (hu : n < 26305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26289 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 26241 ≤ n) (hu : n < 26305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26257
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 26273
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 26289
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [5261, 1879, 79, 6577, 26309, 877, 317, 23, 179, 223, 277, 43, 26317, 13159, 283, 47]

private theorem subinterval11_0 {n : ℕ} (hl : 26305 ≤ n) (hu : n < 26321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26305 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [26321, 107, 2393, 6581, 1, 13163, 3761, 1097, 233, 2633, 131, 227, 1549, 2, 229, 823]

private theorem subinterval11_16 {n : ℕ} (hl : 26321 ≤ n) (hu : n < 26337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26321 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [8779, 1013, 26339, 439, 71, 13171, 2927, 89, 479, 4391, 26347, 941, 8783, 31, 2027, 61]

private theorem subinterval11_32 {n : ℕ} (hl : 26337 ≤ n) (hu : n < 26353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26337 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [73, 13177, 251, 599, 26357, 191, 613, 659, 101, 269, 643, 1, 5273, 13183, 47, 103]

private theorem subinterval11_48 {n : ℕ} (hl : 26353 ≤ n) (hu : n < 26369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26353 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 26305 ≤ n) (hu : n < 26369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26321
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 26337
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 26353
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [3767, 293, 26371, 347, 149, 13187, 211, 157, 2029, 109, 977, 1319, 37, 4397, 3769, 97]

private theorem subinterval12_0 {n : ℕ} (hl : 26369 ≤ n) (hu : n < 26385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26369 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [1759, 167, 26387, 733, 2399, 29, 463, 3299, 26393, 83, 5279, 6599, 419, 197, 26399, 0]

private theorem subinterval12_16 {n : ℕ} (hl : 26385 ≤ n) (hu : n < 26401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26385 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [1553, 307, 677, 41, 5281, 163, 26407, 3301, 8803, 139, 11, 71, 433, 281, 587, 127]

private theorem subinterval12_32 {n : ℕ} (hl : 26401 ≤ n) (hu : n < 26417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26401 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [26417, 37, 911, 1321, 8807, 1201, 26423, 367, 151, 181, 383, 6607, 107, 881, 26431, 59]

private theorem subinterval12_48 {n : ℕ} (hl : 26417 ≤ n) (hu : n < 26433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26417 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 26369 ≤ n) (hu : n < 26433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26385
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 26401
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 26417
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [89, 13217, 311, 2203, 26437, 13219, 1259, 661, 193, 113, 853, 601, 43, 1889, 499, 29]

private theorem subinterval13_0 {n : ℕ} (hl : 26433 ≤ n) (hu : n < 26449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26433 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [26449, 2, 2939, 389, 3779, 4409, 37, 3307, 8819, 13229, 26459, 0, 563, 131, 8821, 827]

private theorem subinterval13_16 {n : ℕ} (hl : 26449 ≤ n) (hu : n < 26465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26449 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [79, 401, 199, 509, 173, 2647, 257, 1103, 1151, 61, 353, 6619, 83, 1471, 26479, 331]

private theorem subinterval13_32 {n : ℕ} (hl : 26465 ≤ n) (hu : n < 26481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26465 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [97, 13241, 373, 2207, 5297, 41, 109, 11, 26489, 883, 449, 179, 8831, 1019, 757, 0]

private theorem subinterval13_48 {n : ℕ} (hl : 26481 ≤ n) (hu : n < 26497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26481 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 26433 ≤ n) (hu : n < 26497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26449
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 26465
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 26481
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [26497, 13249, 73, 53, 26501, 631, 1559, 3313, 31, 457, 2039, 1, 541, 241, 8837, 1657]

private theorem subinterval14_0 {n : ℕ} (hl : 26497 ≤ n) (hu : n < 26513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26497 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [26513, 491, 5303, 947, 8839, 13259, 1153, 0, 2411, 149, 421, 349, 1061, 4421, 647, 829]

private theorem subinterval14_16 {n : ℕ} (hl : 26513 ≤ n) (hu : n < 26529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26513 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [239, 379, 617, 67, 157, 13267, 61, 107, 223, 4423, 26539, 1327, 983, 577, 127, 79]

private theorem subinterval14_32 {n : ℕ} (hl : 26529 ≤ n) (hu : n < 26545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26529 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [5309, 1021, 8849, 6637, 191, 59, 3793, 3319, 167, 71, 113, 2213, 26557, 271, 227, 83]

private theorem subinterval14_48 {n : ℕ} (hl : 26545 ≤ n) (hu : n < 26561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26545 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 26497 ≤ n) (hu : n < 26561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26513
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 26529
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 26545
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [26561, 233, 263, 229, 23, 359, 857, 41, 1, 2657, 521, 73, 26573, 103, 1063, 151]

private theorem subinterval15_0 {n : ℕ} (hl : 26561 ≤ n) (hu : n < 26577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26561 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [2953, 137, 3797, 443, 1399, 13291, 8861, 3323, 409, 211, 2417, 23, 8863, 2659, 26591, 277]

private theorem subinterval15_16 {n : ℕ} (hl : 26577 ≤ n) (hu : n < 26593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26577 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [131, 13297, 197, 109, 26597, 31, 397, 1, 8867, 283, 719, 739, 313, 251, 181, 1663]

private theorem subinterval15_32 {n : ℕ} (hl : 26593 ≤ n) (hu : n < 26609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26593 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [59, 887, 89, 6653, 2957, 1901, 5323, 1109, 619, 13309, 467, 1, 3803, 29, 337, 13]

private theorem subinterval15_48 {n : ℕ} (hl : 26609 ≤ n) (hu : n < 26625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 26609 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 26561 ≤ n) (hu : n < 26625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 26577
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 26593
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 26609
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_9 {n : ℕ} (hl : 25601 ≤ n) (hu : n < 26625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25665
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 25729
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 25793
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 25857
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 25921
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 25985
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 26049
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 26113
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 26177
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 26241
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 26305
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 26369
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 26433
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 26497
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 26561
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
